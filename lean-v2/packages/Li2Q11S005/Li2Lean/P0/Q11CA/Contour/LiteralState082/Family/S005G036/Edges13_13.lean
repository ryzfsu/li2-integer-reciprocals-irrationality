/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G036.Coordinates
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

def q11EdgeS005G036082F04U : Rat := ((2967336961118944662634429 : Rat) / 679239036534770486605000)
def q11EdgeS005G036082F04LogArgument : Rat := ((8822767525480073258055807840929756130338496156041 : Rat) / 461365668752683275891641698903748484426025000000)
def q11EdgeS005G036082F04AtanArgument : Rat := ((2967336961118944662634429 : Rat) / 132961966958450000000000)
theorem q11EdgeS005G036082F04U_exact : q11EdgeS005G036082X + frequencyEdge 4 = q11EdgeS005G036082F04U := by
  have hBridge1 : q11EdgeS005G036082X = N3.frac (-89238703287522527088071) (679239036534770486605000) := by simp only [q11EdgeS005G036082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-89238703287522527088071 : Int) * 2 + (9 : Int) * 679239036534770486605000) * (679239036534770486605000 : Int) = (2967336961118944662634429 : Int) * 679239036534770486605000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G036082X + frequencyEdge 4) = N3.frac (2967336961118944662634429) (679239036534770486605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G036082F04U = N3.frac (2967336961118944662634429) (679239036534770486605000) := by simp only [q11EdgeS005G036082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2967336961118944662634429 : Int) * 679239036534770486605000 = (2967336961118944662634429 : Int) * 679239036534770486605000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G036082X + frequencyEdge 4) = q11EdgeS005G036082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G036082F04LogArgument_exact : q11EdgeS005G036082F04U ^ 2 + q11EdgeS005G036082Y ^ 2 = q11EdgeS005G036082F04LogArgument := by
  have hBridge1 : q11EdgeS005G036082F04U = N3.frac (2967336961118944662634429) (679239036534770486605000) := by simp only [q11EdgeS005G036082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (461365668752683275891641698903748484426025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2967336961118944662634429 : Int) * (2967336961118944662634429 : Int) * (461365668752683275891641698903748484426025000000 : Int) = (8805088640822613308511781438429756130338496156041 : Int) * 679239036534770486605000 * 679239036534770486605000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082F04U * q11EdgeS005G036082F04U) = N3.frac (8805088640822613308511781438429756130338496156041) (461365668752683275891641698903748484426025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082F04U ^ 2) = (q11EdgeS005G036082F04U * q11EdgeS005G036082F04U) := pow_two q11EdgeS005G036082F04U
  have hBridge8 : (q11EdgeS005G036082F04U ^ 2) = N3.frac (8805088640822613308511781438429756130338496156041) (461365668752683275891641698903748484426025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082Y = N3.frac (26592393391690000000) (135847807306954097321) := by simp only [q11EdgeS005G036082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (18454626750107331035665667956149939377041 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (26592393391690000000 : Int) * (26592393391690000000 : Int) * (18454626750107331035665667956149939377041 : Int) = (707155386298397981761056100000000000000 : Int) * 135847807306954097321 * 135847807306954097321 := by decide +kernel
  have hBridge14 : (q11EdgeS005G036082Y * q11EdgeS005G036082Y) = N3.frac (707155386298397981761056100000000000000) (18454626750107331035665667956149939377041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G036082Y ^ 2) = (q11EdgeS005G036082Y * q11EdgeS005G036082Y) := pow_two q11EdgeS005G036082Y
  have hBridge16 : (q11EdgeS005G036082Y ^ 2) = N3.frac (707155386298397981761056100000000000000) (18454626750107331035665667956149939377041) := hBridge15.trans hBridge14
  have hInt17 : (461365668752683275891641698903748484426025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (18454626750107331035665667956149939377041 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (461365668752683275891641698903748484426025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((8805088640822613308511781438429756130338496156041 : Int) * 18454626750107331035665667956149939377041 + (707155386298397981761056100000000000000 : Int) * 461365668752683275891641698903748484426025000000) * (461365668752683275891641698903748484426025000000 : Int) = (8822767525480073258055807840929756130338496156041 : Int) * 461365668752683275891641698903748484426025000000 * 18454626750107331035665667956149939377041 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G036082F04U ^ 2) + (q11EdgeS005G036082Y ^ 2)) = N3.frac (8822767525480073258055807840929756130338496156041) (461365668752683275891641698903748484426025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G036082F04LogArgument = N3.frac (8822767525480073258055807840929756130338496156041) (461365668752683275891641698903748484426025000000) := by simp only [q11EdgeS005G036082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (461365668752683275891641698903748484426025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (461365668752683275891641698903748484426025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (8822767525480073258055807840929756130338496156041 : Int) * 461365668752683275891641698903748484426025000000 = (8822767525480073258055807840929756130338496156041 : Int) * 461365668752683275891641698903748484426025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G036082F04U ^ 2) + (q11EdgeS005G036082Y ^ 2)) = q11EdgeS005G036082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G036082F04AtanArgument_exact : q11EdgeS005G036082F04U / q11EdgeS005G036082Y = q11EdgeS005G036082F04AtanArgument := by
  have hBridge1 : q11EdgeS005G036082F04U = N3.frac (2967336961118944662634429) (679239036534770486605000) := by simp only [q11EdgeS005G036082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082Y = N3.frac (26592393391690000000) (135847807306954097321) := by simp only [q11EdgeS005G036082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (132961966958450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (26592393391690000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (2967336961118944662634429 : Int) * 135847807306954097321 * (132961966958450000000000 : Int) = (2967336961118944662634429 : Int) * 679239036534770486605000 * (26592393391690000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082F04U / q11EdgeS005G036082Y) = N3.frac (2967336961118944662634429) (132961966958450000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G036082F04AtanArgument = N3.frac (2967336961118944662634429) (132961966958450000000000) := by simp only [q11EdgeS005G036082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (132961966958450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (132961966958450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2967336961118944662634429 : Int) * 132961966958450000000000 = (2967336961118944662634429 : Int) * 132961966958450000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G036082F04U / q11EdgeS005G036082Y) = q11EdgeS005G036082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G036082F04LogK : Int := 4
def q11EdgeS005G036082F04LogDown : Rat := ((657066627165 : Rat) / 549755813888)
def q11EdgeS005G036082F04LogUp : Rat := ((1314133254331 : Rat) / 1099511627776)
def q11EdgeS005G036082F04LogY : Rat := ((107310813277 : Rat) / 1206822441053)
theorem q11EdgeS005G036082F04LogK_exact : logRed q11EdgeS005G036082F04LogArgument = q11EdgeS005G036082F04LogK := by
  have hBridge1 : q11EdgeS005G036082F04LogArgument = N3.frac (8822767525480073258055807840929756130338496156041) (461365668752683275891641698903748484426025000000) := by simp only [q11EdgeS005G036082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (461365668752683275891641698903748484426025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (199078386515949265790461553150585378162930621561 : Int) * 8822767525480073258055807840929756130338496156041 + (-3807006984993987020246262953989656487757750144775 : Int) * 461365668752683275891641698903748484426025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G036082F04LogArgument.num = (8822767525480073258055807840929756130338496156041 : Int) ∧ q11EdgeS005G036082F04LogArgument.den = (461365668752683275891641698903748484426025000000 : Nat) := N3.canonical hInt2 (199078386515949265790461553150585378162930621561) (-3807006984993987020246262953989656487757750144775) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 162 ≤ 8822767525480073258055807840929756130338496156041 := by decide +kernel
  have hInt6 : (8822767525480073258055807840929756130338496156041 : Nat) < 2 ^ (162 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 8822767525480073258055807840929756130338496156041 = 162 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 158 ≤ 461365668752683275891641698903748484426025000000 := by decide +kernel
  have hInt9 : (461365668752683275891641698903748484426025000000 : Nat) < 2 ^ (158 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 461365668752683275891641698903748484426025000000 = 158 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (461365668752683275891641698903748484426025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (7381850700042932414266267182459975750816400000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (8822767525480073258055807840929756130338496156041 : Int) * 1 * (7381850700042932414266267182459975750816400000000 : Int) = (8822767525480073258055807840929756130338496156041 : Int) * 461365668752683275891641698903748484426025000000 * (16 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G036082F04LogArgument / pow2z (4 : Int)) = N3.frac (8822767525480073258055807840929756130338496156041) (7381850700042932414266267182459975750816400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (7381850700042932414266267182459975750816400000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (8822767525480073258055807840929756130338496156041 : Int) * 3 ≤ (4 : Int) * 7381850700042932414266267182459975750816400000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G036082F04LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (7381850700042932414266267182459975750816400000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 7381850700042932414266267182459975750816400000000 ≤ (8822767525480073258055807840929756130338496156041 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G036082F04LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (162 : Int) - 158 = 4 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G036082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G036082F04LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 8822767525480073258055807840929756130338496156041 : Int) - (Nat.log2 461365668752683275891641698903748484426025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G036082F04LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS005G036082F04LogDown_exact : rdn (q11EdgeS005G036082F04LogArgument / pow2z q11EdgeS005G036082F04LogK) = q11EdgeS005G036082F04LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G036082F04LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G036082F04LogK]
  have hBridge8 : pow2z q11EdgeS005G036082F04LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082F04LogArgument = N3.frac (8822767525480073258055807840929756130338496156041) (461365668752683275891641698903748484426025000000) := by simp only [q11EdgeS005G036082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (461365668752683275891641698903748484426025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (7381850700042932414266267182459975750816400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8822767525480073258055807840929756130338496156041 : Int) * 1 * (7381850700042932414266267182459975750816400000000 : Int) = (8822767525480073258055807840929756130338496156041 : Int) * 461365668752683275891641698903748484426025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082F04LogArgument / pow2z q11EdgeS005G036082F04LogK) = N3.frac (8822767525480073258055807840929756130338496156041) (7381850700042932414266267182459975750816400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (7381850700042932414266267182459975750816400000000 : Nat) := by decide +kernel
  have hInt17 : (1314133254330 : Int) * 7381850700042932414266267182459975750816400000000 ≤ (8822767525480073258055807840929756130338496156041 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (8822767525480073258055807840929756130338496156041 : Int) * 1099511627776 < ((1314133254330 : Int)+1) * 7381850700042932414266267182459975750816400000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G036082F04LogArgument / pow2z q11EdgeS005G036082F04LogK)) = N3.frac (1314133254330) 1099511627776 := root129_rdn_cert (1314133254330 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G036082F04LogDown = N3.frac (657066627165) (549755813888) := by simp only [q11EdgeS005G036082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1314133254330 : Int) * 549755813888 = (657066627165 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G036082F04LogArgument / pow2z q11EdgeS005G036082F04LogK)) = q11EdgeS005G036082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G036082F04LogUp_exact : rup (q11EdgeS005G036082F04LogArgument / pow2z q11EdgeS005G036082F04LogK) = q11EdgeS005G036082F04LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G036082F04LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G036082F04LogK]
  have hBridge8 : pow2z q11EdgeS005G036082F04LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082F04LogArgument = N3.frac (8822767525480073258055807840929756130338496156041) (461365668752683275891641698903748484426025000000) := by simp only [q11EdgeS005G036082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (461365668752683275891641698903748484426025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (7381850700042932414266267182459975750816400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8822767525480073258055807840929756130338496156041 : Int) * 1 * (7381850700042932414266267182459975750816400000000 : Int) = (8822767525480073258055807840929756130338496156041 : Int) * 461365668752683275891641698903748484426025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082F04LogArgument / pow2z q11EdgeS005G036082F04LogK) = N3.frac (8822767525480073258055807840929756130338496156041) (7381850700042932414266267182459975750816400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (7381850700042932414266267182459975750816400000000 : Nat) := by decide +kernel
  have hInt17 : ((1314133254331 : Int)-1) * 7381850700042932414266267182459975750816400000000 < (8822767525480073258055807840929756130338496156041 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (8822767525480073258055807840929756130338496156041 : Int) * 1099511627776 ≤ (1314133254331 : Int) * 7381850700042932414266267182459975750816400000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G036082F04LogArgument / pow2z q11EdgeS005G036082F04LogK)) = N3.frac (1314133254331) 1099511627776 := root129_rup_cert (1314133254331 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G036082F04LogUp = N3.frac (1314133254331) (1099511627776) := by simp only [q11EdgeS005G036082F04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1314133254331 : Int) * 1099511627776 = (1314133254331 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G036082F04LogArgument / pow2z q11EdgeS005G036082F04LogK)) = q11EdgeS005G036082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G036082F04LogY_exact : logCoordinate q11EdgeS005G036082F04LogDown = q11EdgeS005G036082F04LogY := by
  have hBridge1 : q11EdgeS005G036082F04LogDown = N3.frac (657066627165) (549755813888) := by simp only [q11EdgeS005G036082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((657066627165 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (107310813277 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G036082F04LogDown - (1 : Rat)) = N3.frac (107310813277) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((657066627165 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1206822441053 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G036082F04LogDown + (1 : Rat)) = N3.frac (1206822441053) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1206822441053 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1206822441053 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (107310813277 : Int) * 549755813888 * (1206822441053 : Int) = (107310813277 : Int) * 549755813888 * (1206822441053 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G036082F04LogDown - (1 : Rat)) / (q11EdgeS005G036082F04LogDown + (1 : Rat))) = N3.frac (107310813277) (1206822441053) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G036082F04LogDown = ((q11EdgeS005G036082F04LogDown - (1 : Rat)) / (q11EdgeS005G036082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G036082F04LogDown = N3.frac (107310813277) (1206822441053) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G036082F04LogY = N3.frac (107310813277) (1206822441053) := by simp only [q11EdgeS005G036082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1206822441053 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1206822441053 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (107310813277 : Int) * 1206822441053 = (107310813277 : Int) * 1206822441053 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G036082F04LogDown = q11EdgeS005G036082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G036082F04LogH0 : Rat := ((22765939558809899801510189799578208894068100876828626638513511873539005835600364986162770105087977018023899628950934271713612 : Rat) / 22705810683340550531119115356041869363877218175516536998282982848055856187836501817098094088655086859325563454442423954164785)
def q11EdgeS005G036082F04LogH1 : Rat := ((5221509941319664123640593470494091209023734790371146801868031645857365506477800938694749523004404163 : Rat) / 15590148708029573707760708592177920062761816585595575957105992224247897019788760590047387109538605865)
def q11EdgeS005G036082F04LogH2 : Rat := ((2153051720105690854008120098733847792515065012345345056164234717028581062752 : Rat) / 10704428929146585332274345687247615846835614079498786110301118192047892581985)
def q11EdgeS005G036082F04LogH3 : Rat := ((211294644290858427610920760244597701157570863571999 : Rat) / 1469964152941458268639904403357658654572401004507333)
def q11EdgeS005G036082F04LogH4 : Rat := ((16124264942335878692545460 : Rat) / 144185620018683044315132091)
def q11EdgeS005G036082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G036082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G036082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G036082F04LogP1 : Rat := ((11515610646171159478729 : Rat) / 1456420404229121659748809)
def q11EdgeS005G036082F04LogP2 : Rat := ((132609288554210549146860261465026783003455441 : Rat) / 2121160393854918136565518619563721002268976918481)
def q11EdgeS005G036082F04LogP3 : Rat := ((1527076935056050284584652468051095417049081961209120116287338814489 : Rat) / 3089301278252982779877156042495704429101187324530674202107104817329839129)
def q11EdgeS005G036082F04LogP4 : Rat := ((17585223410853876956057626202406490477237466955145864371299786844803036224164546072504481 : Rat) / 4499321416458751430811171310873858603971664238267121488342277698195641275552311858599534519347361)
def q11EdgeS005G036082F04LogP5 : Rat := ((202504585925327215097886031466508261098862421894201187521003051217496398540658188511094597385597497207476684649 : Rat) / 6552903516115598998879975571729255227670192835646908224612693462642382738192352616767126721112579180180537793489877043049)
def q11EdgeS005G036082F04LogP6 : Rat := ((2331963965580180418581959312305324955812665809445660201549003037242632450487067471844089726624794673835100774375047915759943956331121 : Rat) / 9543782387815513334436981977089177592928930312940004842971165134101708634463816063577810341551730560693847506573209335036158324210762637019478641)
theorem q11EdgeS005G036082F04LogH6_exact : hsum (q11EdgeS005G036082F04LogY ^ 2) 6 0 = q11EdgeS005G036082F04LogH6 := by
  have hBridge1 : q11EdgeS005G036082F04LogY = N3.frac (107310813277) (1206822441053) := by simp only [q11EdgeS005G036082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1206822441053 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1206822441053 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1456420404229121659748809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (107310813277 : Int) * (107310813277 : Int) * (1456420404229121659748809 : Int) = (11515610646171159478729 : Int) * 1206822441053 * 1206822441053 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082F04LogY * q11EdgeS005G036082F04LogY) = N3.frac (11515610646171159478729) (1456420404229121659748809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082F04LogY ^ 2) = (q11EdgeS005G036082F04LogY * q11EdgeS005G036082F04LogY) := pow_two q11EdgeS005G036082F04LogY
  have hBridge8 : (q11EdgeS005G036082F04LogY ^ 2) = N3.frac (11515610646171159478729) (1456420404229121659748809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082F04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G036082F04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G036082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G036082F04LogH5_exact : hsum (q11EdgeS005G036082F04LogY ^ 2) 5 1 = q11EdgeS005G036082F04LogH5 := by
  have hBridge1 : q11EdgeS005G036082F04LogY = N3.frac (107310813277) (1206822441053) := by simp only [q11EdgeS005G036082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1206822441053 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1206822441053 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1456420404229121659748809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (107310813277 : Int) * (107310813277 : Int) * (1456420404229121659748809 : Int) = (11515610646171159478729 : Int) * 1206822441053 * 1206822441053 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082F04LogY * q11EdgeS005G036082F04LogY) = N3.frac (11515610646171159478729) (1456420404229121659748809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082F04LogY ^ 2) = (q11EdgeS005G036082F04LogY * q11EdgeS005G036082F04LogY) := pow_two q11EdgeS005G036082F04LogY
  have hBridge8 : (q11EdgeS005G036082F04LogY ^ 2) = N3.frac (11515610646171159478729) (1456420404229121659748809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082F04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G036082F04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G036082F04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G036082F04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1456420404229121659748809 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (11515610646171159478729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1456420404229121659748809 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G036082F04LogY ^ 2) * q11EdgeS005G036082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G036082F04LogY ^ 2) * q11EdgeS005G036082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G036082F04LogY ^ 2) * q11EdgeS005G036082F04LogH6)) = q11EdgeS005G036082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G036082F04LogY ^ 2) 5 0 q11EdgeS005G036082F04LogH6 q11EdgeS005G036082F04LogH5 q11EdgeS005G036082F04LogH6_exact hBridge32
theorem q11EdgeS005G036082F04LogH4_exact : hsum (q11EdgeS005G036082F04LogY ^ 2) 4 2 = q11EdgeS005G036082F04LogH4 := by
  have hBridge1 : q11EdgeS005G036082F04LogY = N3.frac (107310813277) (1206822441053) := by simp only [q11EdgeS005G036082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1206822441053 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1206822441053 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1456420404229121659748809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (107310813277 : Int) * (107310813277 : Int) * (1456420404229121659748809 : Int) = (11515610646171159478729 : Int) * 1206822441053 * 1206822441053 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082F04LogY * q11EdgeS005G036082F04LogY) = N3.frac (11515610646171159478729) (1456420404229121659748809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082F04LogY ^ 2) = (q11EdgeS005G036082F04LogY * q11EdgeS005G036082F04LogY) := pow_two q11EdgeS005G036082F04LogY
  have hBridge8 : (q11EdgeS005G036082F04LogY ^ 2) = N3.frac (11515610646171159478729) (1456420404229121659748809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082F04LogH4 = N3.frac (16124264942335878692545460) (144185620018683044315132091) := by simp only [q11EdgeS005G036082F04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G036082F04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G036082F04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1456420404229121659748809 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (16020624446520338257236899 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (11515610646171159478729 : Int) * (1 : Int) * (16020624446520338257236899 : Int) = (11515610646171159478729 : Int) * 1456420404229121659748809 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G036082F04LogY ^ 2) * q11EdgeS005G036082F04LogH5) = N3.frac (11515610646171159478729) (16020624446520338257236899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (16020624446520338257236899 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (144185620018683044315132091 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 16020624446520338257236899 + (11515610646171159478729 : Int) * 9) * (144185620018683044315132091 : Int) = (16124264942335878692545460 : Int) * 9 * 16020624446520338257236899 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G036082F04LogY ^ 2) * q11EdgeS005G036082F04LogH5)) = N3.frac (16124264942335878692545460) (144185620018683044315132091) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (144185620018683044315132091 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (144185620018683044315132091 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (16124264942335878692545460 : Int) * 144185620018683044315132091 = (16124264942335878692545460 : Int) * 144185620018683044315132091 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G036082F04LogY ^ 2) * q11EdgeS005G036082F04LogH5)) = q11EdgeS005G036082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G036082F04LogY ^ 2) 4 1 q11EdgeS005G036082F04LogH5 q11EdgeS005G036082F04LogH4 q11EdgeS005G036082F04LogH5_exact hBridge32
theorem q11EdgeS005G036082F04LogH3_exact : hsum (q11EdgeS005G036082F04LogY ^ 2) 3 3 = q11EdgeS005G036082F04LogH3 := by
  have hBridge1 : q11EdgeS005G036082F04LogY = N3.frac (107310813277) (1206822441053) := by simp only [q11EdgeS005G036082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1206822441053 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1206822441053 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1456420404229121659748809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (107310813277 : Int) * (107310813277 : Int) * (1456420404229121659748809 : Int) = (11515610646171159478729 : Int) * 1206822441053 * 1206822441053 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082F04LogY * q11EdgeS005G036082F04LogY) = N3.frac (11515610646171159478729) (1456420404229121659748809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082F04LogY ^ 2) = (q11EdgeS005G036082F04LogY * q11EdgeS005G036082F04LogY) := pow_two q11EdgeS005G036082F04LogY
  have hBridge8 : (q11EdgeS005G036082F04LogY ^ 2) = N3.frac (11515610646171159478729) (1456420404229121659748809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082F04LogH3 = N3.frac (211294644290858427610920760244597701157570863571999) (1469964152941458268639904403357658654572401004507333) := by simp only [q11EdgeS005G036082F04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G036082F04LogH4 = N3.frac (16124264942335878692545460) (144185620018683044315132091) := by simp only [q11EdgeS005G036082F04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1456420404229121659748809 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (144185620018683044315132091 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (209994878991636895519986343336808379224628714929619 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (11515610646171159478729 : Int) * (16124264942335878692545460 : Int) * (209994878991636895519986343336808379224628714929619 : Int) = (185680757031647441562059558255617418991735520340 : Int) * 1456420404229121659748809 * 144185620018683044315132091 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G036082F04LogY ^ 2) * q11EdgeS005G036082F04LogH4) = N3.frac (185680757031647441562059558255617418991735520340) (209994878991636895519986343336808379224628714929619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (209994878991636895519986343336808379224628714929619 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1469964152941458268639904403357658654572401004507333 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 209994878991636895519986343336808379224628714929619 + (185680757031647441562059558255617418991735520340 : Int) * 7) * (1469964152941458268639904403357658654572401004507333 : Int) = (211294644290858427610920760244597701157570863571999 : Int) * 7 * 209994878991636895519986343336808379224628714929619 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G036082F04LogY ^ 2) * q11EdgeS005G036082F04LogH4)) = N3.frac (211294644290858427610920760244597701157570863571999) (1469964152941458268639904403357658654572401004507333) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1469964152941458268639904403357658654572401004507333 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1469964152941458268639904403357658654572401004507333 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (211294644290858427610920760244597701157570863571999 : Int) * 1469964152941458268639904403357658654572401004507333 = (211294644290858427610920760244597701157570863571999 : Int) * 1469964152941458268639904403357658654572401004507333 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G036082F04LogY ^ 2) * q11EdgeS005G036082F04LogH4)) = q11EdgeS005G036082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G036082F04LogY ^ 2) 3 2 q11EdgeS005G036082F04LogH4 q11EdgeS005G036082F04LogH3 q11EdgeS005G036082F04LogH4_exact hBridge32
theorem q11EdgeS005G036082F04LogH2_exact : hsum (q11EdgeS005G036082F04LogY ^ 2) 2 4 = q11EdgeS005G036082F04LogH2 := by
  have hBridge1 : q11EdgeS005G036082F04LogY = N3.frac (107310813277) (1206822441053) := by simp only [q11EdgeS005G036082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1206822441053 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1206822441053 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1456420404229121659748809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (107310813277 : Int) * (107310813277 : Int) * (1456420404229121659748809 : Int) = (11515610646171159478729 : Int) * 1206822441053 * 1206822441053 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082F04LogY * q11EdgeS005G036082F04LogY) = N3.frac (11515610646171159478729) (1456420404229121659748809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082F04LogY ^ 2) = (q11EdgeS005G036082F04LogY * q11EdgeS005G036082F04LogY) := pow_two q11EdgeS005G036082F04LogY
  have hBridge8 : (q11EdgeS005G036082F04LogY ^ 2) = N3.frac (11515610646171159478729) (1456420404229121659748809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082F04LogH2 = N3.frac (2153051720105690854008120098733847792515065012345345056164234717028581062752) (10704428929146585332274345687247615846835614079498786110301118192047892581985) := by simp only [q11EdgeS005G036082F04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G036082F04LogH3 = N3.frac (211294644290858427610920760244597701157570863571999) (1469964152941458268639904403357658654572401004507333) := by simp only [q11EdgeS005G036082F04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1456420404229121659748809 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1469964152941458268639904403357658654572401004507333 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2140885785829317066454869137449523169367122815899757222060223638409578516397 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (11515610646171159478729 : Int) * (211294644290858427610920760244597701157570863571999 : Int) * (2140885785829317066454869137449523169367122815899757222060223638409578516397 : Int) = (2433186855274757510650192256864924629588439289117566820802215723800509271 : Int) * 1456420404229121659748809 * 1469964152941458268639904403357658654572401004507333 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G036082F04LogY ^ 2) * q11EdgeS005G036082F04LogH3) = N3.frac (2433186855274757510650192256864924629588439289117566820802215723800509271) (2140885785829317066454869137449523169367122815899757222060223638409578516397) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2140885785829317066454869137449523169367122815899757222060223638409578516397 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (10704428929146585332274345687247615846835614079498786110301118192047892581985 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2140885785829317066454869137449523169367122815899757222060223638409578516397 + (2433186855274757510650192256864924629588439289117566820802215723800509271 : Int) * 5) * (10704428929146585332274345687247615846835614079498786110301118192047892581985 : Int) = (2153051720105690854008120098733847792515065012345345056164234717028581062752 : Int) * 5 * 2140885785829317066454869137449523169367122815899757222060223638409578516397 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G036082F04LogY ^ 2) * q11EdgeS005G036082F04LogH3)) = N3.frac (2153051720105690854008120098733847792515065012345345056164234717028581062752) (10704428929146585332274345687247615846835614079498786110301118192047892581985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10704428929146585332274345687247615846835614079498786110301118192047892581985 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (10704428929146585332274345687247615846835614079498786110301118192047892581985 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2153051720105690854008120098733847792515065012345345056164234717028581062752 : Int) * 10704428929146585332274345687247615846835614079498786110301118192047892581985 = (2153051720105690854008120098733847792515065012345345056164234717028581062752 : Int) * 10704428929146585332274345687247615846835614079498786110301118192047892581985 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G036082F04LogY ^ 2) * q11EdgeS005G036082F04LogH3)) = q11EdgeS005G036082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G036082F04LogY ^ 2) 2 3 q11EdgeS005G036082F04LogH3 q11EdgeS005G036082F04LogH2 q11EdgeS005G036082F04LogH3_exact hBridge32
theorem q11EdgeS005G036082F04LogH1_exact : hsum (q11EdgeS005G036082F04LogY ^ 2) 1 5 = q11EdgeS005G036082F04LogH1 := by
  have hBridge1 : q11EdgeS005G036082F04LogY = N3.frac (107310813277) (1206822441053) := by simp only [q11EdgeS005G036082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1206822441053 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1206822441053 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1456420404229121659748809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (107310813277 : Int) * (107310813277 : Int) * (1456420404229121659748809 : Int) = (11515610646171159478729 : Int) * 1206822441053 * 1206822441053 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082F04LogY * q11EdgeS005G036082F04LogY) = N3.frac (11515610646171159478729) (1456420404229121659748809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082F04LogY ^ 2) = (q11EdgeS005G036082F04LogY * q11EdgeS005G036082F04LogY) := pow_two q11EdgeS005G036082F04LogY
  have hBridge8 : (q11EdgeS005G036082F04LogY ^ 2) = N3.frac (11515610646171159478729) (1456420404229121659748809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082F04LogH1 = N3.frac (5221509941319664123640593470494091209023734790371146801868031645857365506477800938694749523004404163) (15590148708029573707760708592177920062761816585595575957105992224247897019788760590047387109538605865) := by simp only [q11EdgeS005G036082F04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G036082F04LogH2 = N3.frac (2153051720105690854008120098733847792515065012345345056164234717028581062752) (10704428929146585332274345687247615846835614079498786110301118192047892581985) := by simp only [q11EdgeS005G036082F04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1456420404229121659748809 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (10704428929146585332274345687247615846835614079498786110301118192047892581985 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (15590148708029573707760708592177920062761816585595575957105992224247897019788760590047387109538605865 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (11515610646171159478729 : Int) * (2153051720105690854008120098733847792515065012345345056164234717028581062752 : Int) * (15590148708029573707760708592177920062761816585595575957105992224247897019788760590047387109538605865 : Int) = (24793705309806221053690606434784521436462595172621482832700904441399833214880742012287153158202208 : Int) * 1456420404229121659748809 * 10704428929146585332274345687247615846835614079498786110301118192047892581985 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G036082F04LogY ^ 2) * q11EdgeS005G036082F04LogH2) = N3.frac (24793705309806221053690606434784521436462595172621482832700904441399833214880742012287153158202208) (15590148708029573707760708592177920062761816585595575957105992224247897019788760590047387109538605865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (15590148708029573707760708592177920062761816585595575957105992224247897019788760590047387109538605865 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (15590148708029573707760708592177920062761816585595575957105992224247897019788760590047387109538605865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 15590148708029573707760708592177920062761816585595575957105992224247897019788760590047387109538605865 + (24793705309806221053690606434784521436462595172621482832700904441399833214880742012287153158202208 : Int) * 3) * (15590148708029573707760708592177920062761816585595575957105992224247897019788760590047387109538605865 : Int) = (5221509941319664123640593470494091209023734790371146801868031645857365506477800938694749523004404163 : Int) * 3 * 15590148708029573707760708592177920062761816585595575957105992224247897019788760590047387109538605865 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G036082F04LogY ^ 2) * q11EdgeS005G036082F04LogH2)) = N3.frac (5221509941319664123640593470494091209023734790371146801868031645857365506477800938694749523004404163) (15590148708029573707760708592177920062761816585595575957105992224247897019788760590047387109538605865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15590148708029573707760708592177920062761816585595575957105992224247897019788760590047387109538605865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (15590148708029573707760708592177920062761816585595575957105992224247897019788760590047387109538605865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5221509941319664123640593470494091209023734790371146801868031645857365506477800938694749523004404163 : Int) * 15590148708029573707760708592177920062761816585595575957105992224247897019788760590047387109538605865 = (5221509941319664123640593470494091209023734790371146801868031645857365506477800938694749523004404163 : Int) * 15590148708029573707760708592177920062761816585595575957105992224247897019788760590047387109538605865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G036082F04LogY ^ 2) * q11EdgeS005G036082F04LogH2)) = q11EdgeS005G036082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G036082F04LogY ^ 2) 1 4 q11EdgeS005G036082F04LogH2 q11EdgeS005G036082F04LogH1 q11EdgeS005G036082F04LogH2_exact hBridge32
theorem q11EdgeS005G036082F04LogH0_exact : hsum (q11EdgeS005G036082F04LogY ^ 2) 0 6 = q11EdgeS005G036082F04LogH0 := by
  have hBridge1 : q11EdgeS005G036082F04LogY = N3.frac (107310813277) (1206822441053) := by simp only [q11EdgeS005G036082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1206822441053 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1206822441053 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1456420404229121659748809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (107310813277 : Int) * (107310813277 : Int) * (1456420404229121659748809 : Int) = (11515610646171159478729 : Int) * 1206822441053 * 1206822441053 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082F04LogY * q11EdgeS005G036082F04LogY) = N3.frac (11515610646171159478729) (1456420404229121659748809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082F04LogY ^ 2) = (q11EdgeS005G036082F04LogY * q11EdgeS005G036082F04LogY) := pow_two q11EdgeS005G036082F04LogY
  have hBridge8 : (q11EdgeS005G036082F04LogY ^ 2) = N3.frac (11515610646171159478729) (1456420404229121659748809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082F04LogH0 = N3.frac (22765939558809899801510189799578208894068100876828626638513511873539005835600364986162770105087977018023899628950934271713612) (22705810683340550531119115356041869363877218175516536998282982848055856187836501817098094088655086859325563454442423954164785) := by simp only [q11EdgeS005G036082F04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G036082F04LogH1 = N3.frac (5221509941319664123640593470494091209023734790371146801868031645857365506477800938694749523004404163) (15590148708029573707760708592177920062761816585595575957105992224247897019788760590047387109538605865) := by simp only [q11EdgeS005G036082F04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1456420404229121659748809 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (15590148708029573707760708592177920062761816585595575957105992224247897019788760590047387109538605865 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (22705810683340550531119115356041869363877218175516536998282982848055856187836501817098094088655086859325563454442423954164785 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (11515610646171159478729 : Int) * (5221509941319664123640593470494091209023734790371146801868031645857365506477800938694749523004404163 : Int) * (22705810683340550531119115356041869363877218175516536998282982848055856187836501817098094088655086859325563454442423954164785 : Int) = (60128875469349270391074443536339530190882701312089640230529025483149647763863169064676016432890158698336174508510317548827 : Int) * 1456420404229121659748809 * 15590148708029573707760708592177920062761816585595575957105992224247897019788760590047387109538605865 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G036082F04LogY ^ 2) * q11EdgeS005G036082F04LogH1) = N3.frac (60128875469349270391074443536339530190882701312089640230529025483149647763863169064676016432890158698336174508510317548827) (22705810683340550531119115356041869363877218175516536998282982848055856187836501817098094088655086859325563454442423954164785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (22705810683340550531119115356041869363877218175516536998282982848055856187836501817098094088655086859325563454442423954164785 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (22705810683340550531119115356041869363877218175516536998282982848055856187836501817098094088655086859325563454442423954164785 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 22705810683340550531119115356041869363877218175516536998282982848055856187836501817098094088655086859325563454442423954164785 + (60128875469349270391074443536339530190882701312089640230529025483149647763863169064676016432890158698336174508510317548827 : Int) * 1) * (22705810683340550531119115356041869363877218175516536998282982848055856187836501817098094088655086859325563454442423954164785 : Int) = (22765939558809899801510189799578208894068100876828626638513511873539005835600364986162770105087977018023899628950934271713612 : Int) * 1 * 22705810683340550531119115356041869363877218175516536998282982848055856187836501817098094088655086859325563454442423954164785 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G036082F04LogY ^ 2) * q11EdgeS005G036082F04LogH1)) = N3.frac (22765939558809899801510189799578208894068100876828626638513511873539005835600364986162770105087977018023899628950934271713612) (22705810683340550531119115356041869363877218175516536998282982848055856187836501817098094088655086859325563454442423954164785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22705810683340550531119115356041869363877218175516536998282982848055856187836501817098094088655086859325563454442423954164785 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (22705810683340550531119115356041869363877218175516536998282982848055856187836501817098094088655086859325563454442423954164785 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (22765939558809899801510189799578208894068100876828626638513511873539005835600364986162770105087977018023899628950934271713612 : Int) * 22705810683340550531119115356041869363877218175516536998282982848055856187836501817098094088655086859325563454442423954164785 = (22765939558809899801510189799578208894068100876828626638513511873539005835600364986162770105087977018023899628950934271713612 : Int) * 22705810683340550531119115356041869363877218175516536998282982848055856187836501817098094088655086859325563454442423954164785 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G036082F04LogY ^ 2) * q11EdgeS005G036082F04LogH1)) = q11EdgeS005G036082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G036082F04LogY ^ 2) 0 5 q11EdgeS005G036082F04LogH1 q11EdgeS005G036082F04LogH0 q11EdgeS005G036082F04LogH1_exact hBridge32
theorem q11EdgeS005G036082F04LogP0_exact : (q11EdgeS005G036082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G036082F04LogP0 := by
  have hBridge1 : q11EdgeS005G036082F04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G036082F04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G036082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G036082F04LogP1_exact : (q11EdgeS005G036082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G036082F04LogP1 := by
  have hBridge1 : q11EdgeS005G036082F04LogP1 = N3.frac (11515610646171159478729) (1456420404229121659748809) := by simp only [q11EdgeS005G036082F04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082F04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G036082F04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082F04LogY = N3.frac (107310813277) (1206822441053) := by simp only [q11EdgeS005G036082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1206822441053 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1206822441053 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1456420404229121659748809 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (107310813277 : Int) * (107310813277 : Int) * (1456420404229121659748809 : Int) = (11515610646171159478729 : Int) * 1206822441053 * 1206822441053 := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082F04LogY * q11EdgeS005G036082F04LogY) = N3.frac (11515610646171159478729) (1456420404229121659748809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082F04LogY ^ 2) = (q11EdgeS005G036082F04LogY * q11EdgeS005G036082F04LogY) := pow_two q11EdgeS005G036082F04LogY
  have hBridge10 : (q11EdgeS005G036082F04LogY ^ 2) = N3.frac (11515610646171159478729) (1456420404229121659748809) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1456420404229121659748809 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1456420404229121659748809 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (11515610646171159478729 : Int) * (1456420404229121659748809 : Int) = (11515610646171159478729 : Int) * 1 * 1456420404229121659748809 := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082F04LogP0 * (q11EdgeS005G036082F04LogY ^ 2)) = N3.frac (11515610646171159478729) (1456420404229121659748809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1456420404229121659748809 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1456420404229121659748809 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (11515610646171159478729 : Int) * 1456420404229121659748809 = (11515610646171159478729 : Int) * 1456420404229121659748809 := by decide +kernel
  have hBridge19 : (q11EdgeS005G036082F04LogP0 * (q11EdgeS005G036082F04LogY ^ 2)) = q11EdgeS005G036082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082F04LogY ^ 2) 0 q11EdgeS005G036082F04LogP0 q11EdgeS005G036082F04LogP1 q11EdgeS005G036082F04LogP0_exact hBridge19
theorem q11EdgeS005G036082F04LogP2_exact : (q11EdgeS005G036082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G036082F04LogP2 := by
  have hBridge1 : q11EdgeS005G036082F04LogP2 = N3.frac (132609288554210549146860261465026783003455441) (2121160393854918136565518619563721002268976918481) := by simp only [q11EdgeS005G036082F04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082F04LogP1 = N3.frac (11515610646171159478729) (1456420404229121659748809) := by simp only [q11EdgeS005G036082F04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082F04LogY = N3.frac (107310813277) (1206822441053) := by simp only [q11EdgeS005G036082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1206822441053 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1206822441053 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1456420404229121659748809 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (107310813277 : Int) * (107310813277 : Int) * (1456420404229121659748809 : Int) = (11515610646171159478729 : Int) * 1206822441053 * 1206822441053 := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082F04LogY * q11EdgeS005G036082F04LogY) = N3.frac (11515610646171159478729) (1456420404229121659748809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082F04LogY ^ 2) = (q11EdgeS005G036082F04LogY * q11EdgeS005G036082F04LogY) := pow_two q11EdgeS005G036082F04LogY
  have hBridge10 : (q11EdgeS005G036082F04LogY ^ 2) = N3.frac (11515610646171159478729) (1456420404229121659748809) := hBridge9.trans hBridge8
  have hInt11 : (1456420404229121659748809 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1456420404229121659748809 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2121160393854918136565518619563721002268976918481 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11515610646171159478729 : Int) * (11515610646171159478729 : Int) * (2121160393854918136565518619563721002268976918481 : Int) = (132609288554210549146860261465026783003455441 : Int) * 1456420404229121659748809 * 1456420404229121659748809 := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082F04LogP1 * (q11EdgeS005G036082F04LogY ^ 2)) = N3.frac (132609288554210549146860261465026783003455441) (2121160393854918136565518619563721002268976918481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2121160393854918136565518619563721002268976918481 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2121160393854918136565518619563721002268976918481 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (132609288554210549146860261465026783003455441 : Int) * 2121160393854918136565518619563721002268976918481 = (132609288554210549146860261465026783003455441 : Int) * 2121160393854918136565518619563721002268976918481 := by decide +kernel
  have hBridge19 : (q11EdgeS005G036082F04LogP1 * (q11EdgeS005G036082F04LogY ^ 2)) = q11EdgeS005G036082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082F04LogY ^ 2) 1 q11EdgeS005G036082F04LogP1 q11EdgeS005G036082F04LogP2 q11EdgeS005G036082F04LogP1_exact hBridge19
theorem q11EdgeS005G036082F04LogP3_exact : (q11EdgeS005G036082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G036082F04LogP3 := by
  have hBridge1 : q11EdgeS005G036082F04LogP3 = N3.frac (1527076935056050284584652468051095417049081961209120116287338814489) (3089301278252982779877156042495704429101187324530674202107104817329839129) := by simp only [q11EdgeS005G036082F04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082F04LogP2 = N3.frac (132609288554210549146860261465026783003455441) (2121160393854918136565518619563721002268976918481) := by simp only [q11EdgeS005G036082F04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082F04LogY = N3.frac (107310813277) (1206822441053) := by simp only [q11EdgeS005G036082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1206822441053 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1206822441053 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1456420404229121659748809 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (107310813277 : Int) * (107310813277 : Int) * (1456420404229121659748809 : Int) = (11515610646171159478729 : Int) * 1206822441053 * 1206822441053 := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082F04LogY * q11EdgeS005G036082F04LogY) = N3.frac (11515610646171159478729) (1456420404229121659748809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082F04LogY ^ 2) = (q11EdgeS005G036082F04LogY * q11EdgeS005G036082F04LogY) := pow_two q11EdgeS005G036082F04LogY
  have hBridge10 : (q11EdgeS005G036082F04LogY ^ 2) = N3.frac (11515610646171159478729) (1456420404229121659748809) := hBridge9.trans hBridge8
  have hInt11 : (2121160393854918136565518619563721002268976918481 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1456420404229121659748809 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3089301278252982779877156042495704429101187324530674202107104817329839129 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (132609288554210549146860261465026783003455441 : Int) * (11515610646171159478729 : Int) * (3089301278252982779877156042495704429101187324530674202107104817329839129 : Int) = (1527076935056050284584652468051095417049081961209120116287338814489 : Int) * 2121160393854918136565518619563721002268976918481 * 1456420404229121659748809 := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082F04LogP2 * (q11EdgeS005G036082F04LogY ^ 2)) = N3.frac (1527076935056050284584652468051095417049081961209120116287338814489) (3089301278252982779877156042495704429101187324530674202107104817329839129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3089301278252982779877156042495704429101187324530674202107104817329839129 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3089301278252982779877156042495704429101187324530674202107104817329839129 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1527076935056050284584652468051095417049081961209120116287338814489 : Int) * 3089301278252982779877156042495704429101187324530674202107104817329839129 = (1527076935056050284584652468051095417049081961209120116287338814489 : Int) * 3089301278252982779877156042495704429101187324530674202107104817329839129 := by decide +kernel
  have hBridge19 : (q11EdgeS005G036082F04LogP2 * (q11EdgeS005G036082F04LogY ^ 2)) = q11EdgeS005G036082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082F04LogY ^ 2) 2 q11EdgeS005G036082F04LogP2 q11EdgeS005G036082F04LogP3 q11EdgeS005G036082F04LogP2_exact hBridge19
theorem q11EdgeS005G036082F04LogP4_exact : (q11EdgeS005G036082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G036082F04LogP4 := by
  have hBridge1 : q11EdgeS005G036082F04LogP4 = N3.frac (17585223410853876956057626202406490477237466955145864371299786844803036224164546072504481) (4499321416458751430811171310873858603971664238267121488342277698195641275552311858599534519347361) := by simp only [q11EdgeS005G036082F04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082F04LogP3 = N3.frac (1527076935056050284584652468051095417049081961209120116287338814489) (3089301278252982779877156042495704429101187324530674202107104817329839129) := by simp only [q11EdgeS005G036082F04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082F04LogY = N3.frac (107310813277) (1206822441053) := by simp only [q11EdgeS005G036082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1206822441053 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1206822441053 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1456420404229121659748809 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (107310813277 : Int) * (107310813277 : Int) * (1456420404229121659748809 : Int) = (11515610646171159478729 : Int) * 1206822441053 * 1206822441053 := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082F04LogY * q11EdgeS005G036082F04LogY) = N3.frac (11515610646171159478729) (1456420404229121659748809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082F04LogY ^ 2) = (q11EdgeS005G036082F04LogY * q11EdgeS005G036082F04LogY) := pow_two q11EdgeS005G036082F04LogY
  have hBridge10 : (q11EdgeS005G036082F04LogY ^ 2) = N3.frac (11515610646171159478729) (1456420404229121659748809) := hBridge9.trans hBridge8
  have hInt11 : (3089301278252982779877156042495704429101187324530674202107104817329839129 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1456420404229121659748809 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4499321416458751430811171310873858603971664238267121488342277698195641275552311858599534519347361 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1527076935056050284584652468051095417049081961209120116287338814489 : Int) * (11515610646171159478729 : Int) * (4499321416458751430811171310873858603971664238267121488342277698195641275552311858599534519347361 : Int) = (17585223410853876956057626202406490477237466955145864371299786844803036224164546072504481 : Int) * 3089301278252982779877156042495704429101187324530674202107104817329839129 * 1456420404229121659748809 := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082F04LogP3 * (q11EdgeS005G036082F04LogY ^ 2)) = N3.frac (17585223410853876956057626202406490477237466955145864371299786844803036224164546072504481) (4499321416458751430811171310873858603971664238267121488342277698195641275552311858599534519347361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4499321416458751430811171310873858603971664238267121488342277698195641275552311858599534519347361 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4499321416458751430811171310873858603971664238267121488342277698195641275552311858599534519347361 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (17585223410853876956057626202406490477237466955145864371299786844803036224164546072504481 : Int) * 4499321416458751430811171310873858603971664238267121488342277698195641275552311858599534519347361 = (17585223410853876956057626202406490477237466955145864371299786844803036224164546072504481 : Int) * 4499321416458751430811171310873858603971664238267121488342277698195641275552311858599534519347361 := by decide +kernel
  have hBridge19 : (q11EdgeS005G036082F04LogP3 * (q11EdgeS005G036082F04LogY ^ 2)) = q11EdgeS005G036082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082F04LogY ^ 2) 3 q11EdgeS005G036082F04LogP3 q11EdgeS005G036082F04LogP4 q11EdgeS005G036082F04LogP3_exact hBridge19
theorem q11EdgeS005G036082F04LogP5_exact : (q11EdgeS005G036082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G036082F04LogP5 := by
  have hBridge1 : q11EdgeS005G036082F04LogP5 = N3.frac (202504585925327215097886031466508261098862421894201187521003051217496398540658188511094597385597497207476684649) (6552903516115598998879975571729255227670192835646908224612693462642382738192352616767126721112579180180537793489877043049) := by simp only [q11EdgeS005G036082F04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082F04LogP4 = N3.frac (17585223410853876956057626202406490477237466955145864371299786844803036224164546072504481) (4499321416458751430811171310873858603971664238267121488342277698195641275552311858599534519347361) := by simp only [q11EdgeS005G036082F04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082F04LogY = N3.frac (107310813277) (1206822441053) := by simp only [q11EdgeS005G036082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1206822441053 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1206822441053 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1456420404229121659748809 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (107310813277 : Int) * (107310813277 : Int) * (1456420404229121659748809 : Int) = (11515610646171159478729 : Int) * 1206822441053 * 1206822441053 := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082F04LogY * q11EdgeS005G036082F04LogY) = N3.frac (11515610646171159478729) (1456420404229121659748809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082F04LogY ^ 2) = (q11EdgeS005G036082F04LogY * q11EdgeS005G036082F04LogY) := pow_two q11EdgeS005G036082F04LogY
  have hBridge10 : (q11EdgeS005G036082F04LogY ^ 2) = N3.frac (11515610646171159478729) (1456420404229121659748809) := hBridge9.trans hBridge8
  have hInt11 : (4499321416458751430811171310873858603971664238267121488342277698195641275552311858599534519347361 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1456420404229121659748809 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6552903516115598998879975571729255227670192835646908224612693462642382738192352616767126721112579180180537793489877043049 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (17585223410853876956057626202406490477237466955145864371299786844803036224164546072504481 : Int) * (11515610646171159478729 : Int) * (6552903516115598998879975571729255227670192835646908224612693462642382738192352616767126721112579180180537793489877043049 : Int) = (202504585925327215097886031466508261098862421894201187521003051217496398540658188511094597385597497207476684649 : Int) * 4499321416458751430811171310873858603971664238267121488342277698195641275552311858599534519347361 * 1456420404229121659748809 := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082F04LogP4 * (q11EdgeS005G036082F04LogY ^ 2)) = N3.frac (202504585925327215097886031466508261098862421894201187521003051217496398540658188511094597385597497207476684649) (6552903516115598998879975571729255227670192835646908224612693462642382738192352616767126721112579180180537793489877043049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6552903516115598998879975571729255227670192835646908224612693462642382738192352616767126721112579180180537793489877043049 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6552903516115598998879975571729255227670192835646908224612693462642382738192352616767126721112579180180537793489877043049 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (202504585925327215097886031466508261098862421894201187521003051217496398540658188511094597385597497207476684649 : Int) * 6552903516115598998879975571729255227670192835646908224612693462642382738192352616767126721112579180180537793489877043049 = (202504585925327215097886031466508261098862421894201187521003051217496398540658188511094597385597497207476684649 : Int) * 6552903516115598998879975571729255227670192835646908224612693462642382738192352616767126721112579180180537793489877043049 := by decide +kernel
  have hBridge19 : (q11EdgeS005G036082F04LogP4 * (q11EdgeS005G036082F04LogY ^ 2)) = q11EdgeS005G036082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082F04LogY ^ 2) 4 q11EdgeS005G036082F04LogP4 q11EdgeS005G036082F04LogP5 q11EdgeS005G036082F04LogP4_exact hBridge19
theorem q11EdgeS005G036082F04LogP6_exact : (q11EdgeS005G036082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G036082F04LogP6 := by
  have hBridge1 : q11EdgeS005G036082F04LogP6 = N3.frac (2331963965580180418581959312305324955812665809445660201549003037242632450487067471844089726624794673835100774375047915759943956331121) (9543782387815513334436981977089177592928930312940004842971165134101708634463816063577810341551730560693847506573209335036158324210762637019478641) := by simp only [q11EdgeS005G036082F04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082F04LogP5 = N3.frac (202504585925327215097886031466508261098862421894201187521003051217496398540658188511094597385597497207476684649) (6552903516115598998879975571729255227670192835646908224612693462642382738192352616767126721112579180180537793489877043049) := by simp only [q11EdgeS005G036082F04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082F04LogY = N3.frac (107310813277) (1206822441053) := by simp only [q11EdgeS005G036082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1206822441053 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1206822441053 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1456420404229121659748809 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (107310813277 : Int) * (107310813277 : Int) * (1456420404229121659748809 : Int) = (11515610646171159478729 : Int) * 1206822441053 * 1206822441053 := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082F04LogY * q11EdgeS005G036082F04LogY) = N3.frac (11515610646171159478729) (1456420404229121659748809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082F04LogY ^ 2) = (q11EdgeS005G036082F04LogY * q11EdgeS005G036082F04LogY) := pow_two q11EdgeS005G036082F04LogY
  have hBridge10 : (q11EdgeS005G036082F04LogY ^ 2) = N3.frac (11515610646171159478729) (1456420404229121659748809) := hBridge9.trans hBridge8
  have hInt11 : (6552903516115598998879975571729255227670192835646908224612693462642382738192352616767126721112579180180537793489877043049 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1456420404229121659748809 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (9543782387815513334436981977089177592928930312940004842971165134101708634463816063577810341551730560693847506573209335036158324210762637019478641 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (202504585925327215097886031466508261098862421894201187521003051217496398540658188511094597385597497207476684649 : Int) * (11515610646171159478729 : Int) * (9543782387815513334436981977089177592928930312940004842971165134101708634463816063577810341551730560693847506573209335036158324210762637019478641 : Int) = (2331963965580180418581959312305324955812665809445660201549003037242632450487067471844089726624794673835100774375047915759943956331121 : Int) * 6552903516115598998879975571729255227670192835646908224612693462642382738192352616767126721112579180180537793489877043049 * 1456420404229121659748809 := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082F04LogP5 * (q11EdgeS005G036082F04LogY ^ 2)) = N3.frac (2331963965580180418581959312305324955812665809445660201549003037242632450487067471844089726624794673835100774375047915759943956331121) (9543782387815513334436981977089177592928930312940004842971165134101708634463816063577810341551730560693847506573209335036158324210762637019478641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9543782387815513334436981977089177592928930312940004842971165134101708634463816063577810341551730560693847506573209335036158324210762637019478641 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (9543782387815513334436981977089177592928930312940004842971165134101708634463816063577810341551730560693847506573209335036158324210762637019478641 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2331963965580180418581959312305324955812665809445660201549003037242632450487067471844089726624794673835100774375047915759943956331121 : Int) * 9543782387815513334436981977089177592928930312940004842971165134101708634463816063577810341551730560693847506573209335036158324210762637019478641 = (2331963965580180418581959312305324955812665809445660201549003037242632450487067471844089726624794673835100774375047915759943956331121 : Int) * 9543782387815513334436981977089177592928930312940004842971165134101708634463816063577810341551730560693847506573209335036158324210762637019478641 := by decide +kernel
  have hBridge19 : (q11EdgeS005G036082F04LogP5 * (q11EdgeS005G036082F04LogY ^ 2)) = q11EdgeS005G036082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082F04LogY ^ 2) 5 q11EdgeS005G036082F04LogP5 q11EdgeS005G036082F04LogP6 q11EdgeS005G036082F04LogP5_exact hBridge19
def q11EdgeS005G036082F04LogPositive : QI := ⟨((3244548798523 : Rat) / 1099511627776), ((3244548798525 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G036082F04LogPositive_exact : logPos q11EdgeS005G036082F04LogArgument q11EdgeS005G036082F04LogK = q11EdgeS005G036082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G036082F04LogArgument q11EdgeS005G036082F04LogK q11EdgeS005G036082F04LogDown q11EdgeS005G036082F04LogUp q11EdgeS005G036082F04LogY q11EdgeS005G036082F04LogH0 q11EdgeS005G036082F04LogP6 q11EdgeS005G036082F04LogPositive
    q11EdgeS005G036082F04LogDown_exact q11EdgeS005G036082F04LogUp_exact q11EdgeS005G036082F04LogY_exact q11EdgeS005G036082F04LogH0_exact q11EdgeS005G036082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082F04LogDown = N3.frac (657066627165) (549755813888) := by simp only [q11EdgeS005G036082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G036082F04LogUp = N3.frac (1314133254331) (1099511627776) := by simp only [q11EdgeS005G036082F04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G036082F04LogY = N3.frac (107310813277) (1206822441053) := by simp only [q11EdgeS005G036082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G036082F04LogH0 = N3.frac (22765939558809899801510189799578208894068100876828626638513511873539005835600364986162770105087977018023899628950934271713612) (22705810683340550531119115356041869363877218175516536998282982848055856187836501817098094088655086859325563454442423954164785) := by simp only [q11EdgeS005G036082F04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G036082F04LogP6 = N3.frac (2331963965580180418581959312305324955812665809445660201549003037242632450487067471844089726624794673835100774375047915759943956331121) (9543782387815513334436981977089177592928930312940004842971165134101708634463816063577810341551730560693847506573209335036158324210762637019478641) := by simp only [q11EdgeS005G036082F04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (657066627165 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G036082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (1206822441053 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 1206822441053 ≤ (107310813277 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G036082F04LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1206822441053 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (22705810683340550531119115356041869363877218175516536998282982848055856187836501817098094088655086859325563454442423954164785 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (27401881874956329192466066433888345997787640739151926179437058630360898559896762009766592040824601317337019705334853233407466419510918605 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (107310813277 : Int) * (22765939558809899801510189799578208894068100876828626638513511873539005835600364986162770105087977018023899628950934271713612 : Int) * (27401881874956329192466066433888345997787640739151926179437058630360898559896762009766592040824601317337019705334853233407466419510918605 : Int) = (2443031489070916917938939340195367227989442646115356729133871649502866692400324126223161711476173569438829956605743291026559400151226524 : Int) * 1206822441053 * 22705810683340550531119115356041869363877218175516536998282982848055856187836501817098094088655086859325563454442423954164785 := by decide +kernel
  have hBridge21 : (q11EdgeS005G036082F04LogY * q11EdgeS005G036082F04LogH0) = N3.frac (2443031489070916917938939340195367227989442646115356729133871649502866692400324126223161711476173569438829956605743291026559400151226524) (27401881874956329192466066433888345997787640739151926179437058630360898559896762009766592040824601317337019705334853233407466419510918605) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (27401881874956329192466066433888345997787640739151926179437058630360898559896762009766592040824601317337019705334853233407466419510918605 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (27401881874956329192466066433888345997787640739151926179437058630360898559896762009766592040824601317337019705334853233407466419510918605 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (2443031489070916917938939340195367227989442646115356729133871649502866692400324126223161711476173569438829956605743291026559400151226524 : Int) * (27401881874956329192466066433888345997787640739151926179437058630360898559896762009766592040824601317337019705334853233407466419510918605 : Int) = (4886062978141833835877878680390734455978885292230713458267743299005733384800648252446323422952347138877659913211486582053118800302453048 : Int) * 1 * 27401881874956329192466066433888345997787640739151926179437058630360898559896762009766592040824601317337019705334853233407466419510918605 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G036082F04LogY * q11EdgeS005G036082F04LogH0)) = N3.frac (4886062978141833835877878680390734455978885292230713458267743299005733384800648252446323422952347138877659913211486582053118800302453048) (27401881874956329192466066433888345997787640739151926179437058630360898559896762009766592040824601317337019705334853233407466419510918605) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1206822441053 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (9543782387815513334436981977089177592928930312940004842971165134101708634463816063577810341551730560693847506573209335036158324210762637019478641 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (11517650758142146926487510156988927422166722432206383837732103456428188108621789785648566521196127151133089421281217952760703506843418355262614597841015048973 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (107310813277 : Int) * (2331963965580180418581959312305324955812665809445660201549003037242632450487067471844089726624794673835100774375047915759943956331121 : Int) * (11517650758142146926487510156988927422166722432206383837732103456428188108621789785648566521196127151133089421281217952760703506843418355262614597841015048973 : Int) = (250244949679067195870420336883608054746021256469025304766415251095050007838158645174361567509867316682382616687438873256043371453833567615093517 : Int) * 1206822441053 * 9543782387815513334436981977089177592928930312940004842971165134101708634463816063577810341551730560693847506573209335036158324210762637019478641 := by decide +kernel
  have hBridge31 : (q11EdgeS005G036082F04LogY * q11EdgeS005G036082F04LogP6) = N3.frac (250244949679067195870420336883608054746021256469025304766415251095050007838158645174361567509867316682382616687438873256043371453833567615093517) (11517650758142146926487510156988927422166722432206383837732103456428188108621789785648566521196127151133089421281217952760703506843418355262614597841015048973) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1206822441053 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1206822441053 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1456420404229121659748809 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (107310813277 : Int) * (107310813277 : Int) * (1456420404229121659748809 : Int) = (11515610646171159478729 : Int) * 1206822441053 * 1206822441053 := by decide +kernel
  have hBridge36 : (q11EdgeS005G036082F04LogY * q11EdgeS005G036082F04LogY) = N3.frac (11515610646171159478729) (1456420404229121659748809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G036082F04LogY ^ 2) = (q11EdgeS005G036082F04LogY * q11EdgeS005G036082F04LogY) := pow_two q11EdgeS005G036082F04LogY
  have hBridge38 : (q11EdgeS005G036082F04LogY ^ 2) = N3.frac (11515610646171159478729) (1456420404229121659748809) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1456420404229121659748809 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1456420404229121659748809 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 1456420404229121659748809 - (11515610646171159478729 : Int) * 1) * (1456420404229121659748809 : Int) = (1444904793582950500270080 : Int) * 1 * 1456420404229121659748809 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G036082F04LogY ^ 2)) = N3.frac (1444904793582950500270080) (1456420404229121659748809) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (11517650758142146926487510156988927422166722432206383837732103456428188108621789785648566521196127151133089421281217952760703506843418355262614597841015048973 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1456420404229121659748809 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (11426583109471332601220048692029605716598959009007373576231531027395830568144932410944020345193210768492599335411820991752722537776684393207261775418632437760 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1444904793582950500270080 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (250244949679067195870420336883608054746021256469025304766415251095050007838158645174361567509867316682382616687438873256043371453833567615093517 : Int) * 1456420404229121659748809 * (11426583109471332601220048692029605716598959009007373576231531027395830568144932410944020345193210768492599335411820991752722537776684393207261775418632437760 : Int) = (250244949679067195870420336883608054746021256469025304766415251095050007838158645174361567509867316682382616687438873256043371453833567615093517 : Int) * 11517650758142146926487510156988927422166722432206383837732103456428188108621789785648566521196127151133089421281217952760703506843418355262614597841015048973 * (1444904793582950500270080 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G036082F04LogY * q11EdgeS005G036082F04LogP6) / ((1 : Rat) - (q11EdgeS005G036082F04LogY ^ 2))) = N3.frac (250244949679067195870420336883608054746021256469025304766415251095050007838158645174361567509867316682382616687438873256043371453833567615093517) (11426583109471332601220048692029605716598959009007373576231531027395830568144932410944020345193210768492599335411820991752722537776684393207261775418632437760) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (11426583109471332601220048692029605716598959009007373576231531027395830568144932410944020345193210768492599335411820991752722537776684393207261775418632437760 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (5713291554735666300610024346014802858299479504503686788115765513697915284072466205472010172596605384246299667705910495876361268888342196603630887709316218880 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (250244949679067195870420336883608054746021256469025304766415251095050007838158645174361567509867316682382616687438873256043371453833567615093517 : Int) * (5713291554735666300610024346014802858299479504503686788115765513697915284072466205472010172596605384246299667705910495876361268888342196603630887709316218880 : Int) = (250244949679067195870420336883608054746021256469025304766415251095050007838158645174361567509867316682382616687438873256043371453833567615093517 : Int) * 1 * 11426583109471332601220048692029605716598959009007373576231531027395830568144932410944020345193210768492599335411820991752722537776684393207261775418632437760 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G036082F04LogY * q11EdgeS005G036082F04LogP6) / ((1 : Rat) - (q11EdgeS005G036082F04LogY ^ 2)))) = N3.frac (250244949679067195870420336883608054746021256469025304766415251095050007838158645174361567509867316682382616687438873256043371453833567615093517) (5713291554735666300610024346014802858299479504503686788115765513697915284072466205472010172596605384246299667705910495876361268888342196603630887709316218880) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge60 : (q11EdgeS005G036082F04LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS005G036082F04LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS005G036082F04LogK : Rat) = N3.frac (4) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (4 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G036082F04LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1314133254331 : Int) * 549755813888 - (657066627165 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge70 : (q11EdgeS005G036082F04LogUp - q11EdgeS005G036082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1314133254330 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (657066627165 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 549755813888 * (1314133254330 : Int) = (1 : Int) * 1099511627776 * (657066627165 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G036082F04LogUp - q11EdgeS005G036082F04LogDown) / q11EdgeS005G036082F04LogDown) = N3.frac (1) (1314133254330) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (27401881874956329192466066433888345997787640739151926179437058630360898559896762009766592040824601317337019705334853233407466419510918605 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (5713291554735666300610024346014802858299479504503686788115765513697915284072466205472010172596605384246299667705910495876361268888342196603630887709316218880 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (1319770349143938915440915623929419460267179765540351648054741833664218430620739693464034349869815843760895223240065324547439453113207047415438735060852046561280 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((4886062978141833835877878680390734455978885292230713458267743299005733384800648252446323422952347138877659913211486582053118800302453048 : Int) * 5713291554735666300610024346014802858299479504503686788115765513697915284072466205472010172596605384246299667705910495876361268888342196603630887709316218880 - (250244949679067195870420336883608054746021256469025304766415251095050007838158645174361567509867316682382616687438873256043371453833567615093517 : Int) * 27401881874956329192466066433888345997787640739151926179437058630360898559896762009766592040824601317337019705334853233407466419510918605) * (1319770349143938915440915623929419460267179765540351648054741833664218430620739693464034349869815843760895223240065324547439453113207047415438735060852046561280 : Int) = (235329860628786286774238177566005970445551726073400744759088509674818874177482506754804900709854126949793644652396775801158876062502493514170182617341264037701 : Int) * 27401881874956329192466066433888345997787640739151926179437058630360898559896762009766592040824601317337019705334853233407466419510918605 * 5713291554735666300610024346014802858299479504503686788115765513697915284072466205472010172596605384246299667705910495876361268888342196603630887709316218880 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G036082F04LogY * q11EdgeS005G036082F04LogH0)) - ((2 : Rat) * ((q11EdgeS005G036082F04LogY * q11EdgeS005G036082F04LogP6) / ((1 : Rat) - (q11EdgeS005G036082F04LogY ^ 2))))) = N3.frac (235329860628786286774238177566005970445551726073400744759088509674818874177482506754804900709854126949793644652396775801158876062502493514170182617341264037701) (1319770349143938915440915623929419460267179765540351648054741833664218430620739693464034349869815843760895223240065324547439453113207047415438735060852046561280) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G036082F04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1319770349143938915440915623929419460267179765540351648054741833664218430620739693464034349869815843760895223240065324547439453113207047415438735060852046561280 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (125863108553308383506862223046247430826871849588427700810884650579854815542291612001803812968236526847924730609900028662437386809654907933753846651158528000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((235329860628786286774238177566005970445551726073400744759088509674818874177482506754804900709854126949793644652396775801158876062502493514170182617341264037701 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 1319770349143938915440915623929419460267179765540351648054741833664218430620739693464034349869815843760895223240065324547439453113207047415438735060852046561280) * (125863108553308383506862223046247430826871849588427700810884650579854815542291612001803812968236526847924730609900028662437386809654907933753846651158528000000000000000000000 : Int) = (371409439717457756627835717320568087980519875184705054684723904731782948623018924996477241991803053878251646320695625846179130396574332854930182425977658510994363680196235829 : Int) * 1319770349143938915440915623929419460267179765540351648054741833664218430620739693464034349869815843760895223240065324547439453113207047415438735060852046561280 * 250000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G036082F04LogY * q11EdgeS005G036082F04LogH0)) - ((2 : Rat) * ((q11EdgeS005G036082F04LogY * q11EdgeS005G036082F04LogP6) / ((1 : Rat) - (q11EdgeS005G036082F04LogY ^ 2))))) + ((q11EdgeS005G036082F04LogK : Rat) * L2.lo)) = N3.frac (371409439717457756627835717320568087980519875184705054684723904731782948623018924996477241991803053878251646320695625846179130396574332854930182425977658510994363680196235829) (125863108553308383506862223046247430826871849588427700810884650579854815542291612001803812968236526847924730609900028662437386809654907933753846651158528000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (27401881874956329192466066433888345997787640739151926179437058630360898559896762009766592040824601317337019705334853233407466419510918605 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (5713291554735666300610024346014802858299479504503686788115765513697915284072466205472010172596605384246299667705910495876361268888342196603630887709316218880 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (263954069828787783088183124785883892053435953108070329610948366732843686124147938692806869973963168752179044648013064909487890622641409483087747012170409312256 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((4886062978141833835877878680390734455978885292230713458267743299005733384800648252446323422952347138877659913211486582053118800302453048 : Int) * 5713291554735666300610024346014802858299479504503686788115765513697915284072466205472010172596605384246299667705910495876361268888342196603630887709316218880 + (250244949679067195870420336883608054746021256469025304766415251095050007838158645174361567509867316682382616687438873256043371453833567615093517 : Int) * 27401881874956329192466066433888345997787640739151926179437058630360898559896762009766592040824601317337019705334853233407466419510918605) * (263954069828787783088183124785883892053435953108070329610948366732843686124147938692806869973963168752179044648013064909487890622641409483087747012170409312256 : Int) = (47065972125780379988197981322099620928238390598938681315915439873124191604697683971685226000784936398796640670540807314013694564389357110356370745115887448511 : Int) * 27401881874956329192466066433888345997787640739151926179437058630360898559896762009766592040824601317337019705334853233407466419510918605 * 5713291554735666300610024346014802858299479504503686788115765513697915284072466205472010172596605384246299667705910495876361268888342196603630887709316218880 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G036082F04LogY * q11EdgeS005G036082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G036082F04LogY * q11EdgeS005G036082F04LogP6) / ((1 : Rat) - (q11EdgeS005G036082F04LogY ^ 2))))) = N3.frac (47065972125780379988197981322099620928238390598938681315915439873124191604697683971685226000784936398796640670540807314013694564389357110356370745115887448511) (263954069828787783088183124785883892053435953108070329610948366732843686124147938692806869973963168752179044648013064909487890622641409483087747012170409312256) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (263954069828787783088183124785883892053435953108070329610948366732843686124147938692806869973963168752179044648013064909487890622641409483087747012170409312256 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1314133254330 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1319770349143938915440915623929419460267179765540351648054741833664218430620739693464034349869815843760895223240065324547439453113207047415438735060852046561280 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((47065972125780379988197981322099620928238390598938681315915439873124191604697683971685226000784936398796640670540807314013694564389357110356370745115887448511 : Int) * 1314133254330 + (1 : Int) * 263954069828787783088183124785883892053435953108070329610948366732843686124147938692806869973963168752179044648013064909487890622641409483087747012170409312256) * (1319770349143938915440915623929419460267179765540351648054741833664218430620739693464034349869815843760895223240065324547439453113207047415438735060852046561280 : Int) = (235329860629906189532471870090475507051204230687928866038373186904531578989955275214090600104987020088137576127361751918928383233607115560648137345619057014971 : Int) * 263954069828787783088183124785883892053435953108070329610948366732843686124147938692806869973963168752179044648013064909487890622641409483087747012170409312256 * 1314133254330 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G036082F04LogY * q11EdgeS005G036082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G036082F04LogY * q11EdgeS005G036082F04LogP6) / ((1 : Rat) - (q11EdgeS005G036082F04LogY ^ 2))))) + ((q11EdgeS005G036082F04LogUp - q11EdgeS005G036082F04LogDown) / q11EdgeS005G036082F04LogDown)) = N3.frac (235329860629906189532471870090475507051204230687928866038373186904531578989955275214090600104987020088137576127361751918928383233607115560648137345619057014971) (1319770349143938915440915623929419460267179765540351648054741833664218430620739693464034349869815843760895223240065324547439453113207047415438735060852046561280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G036082F04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1319770349143938915440915623929419460267179765540351648054741833664218430620739693464034349869815843760895223240065324547439453113207047415438735060852046561280 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (125863108553308383506862223046247430826871849588427700810884650579854815542291612001803812968236526847924730609900028662437386809654907933753846651158528000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((235329860629906189532471870090475507051204230687928866038373186904531578989955275214090600104987020088137576127361751918928383233607115560648137345619057014971 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 1319770349143938915440915623929419460267179765540351648054741833664218430620739693464034349869815843760895223240065324547439453113207047415438735060852046561280) * (125863108553308383506862223046247430826871849588427700810884650579854815542291612001803812968236526847924730609900028662437386809654907933753846651158528000000000000000000000 : Int) = (371409439717564558878079168812977345131877160408689372380375283009740303302574029804706933794554199423467259578527603642048298493504348737867395612311374061124421486234463691 : Int) * 1319770349143938915440915623929419460267179765540351648054741833664218430620739693464034349869815843760895223240065324547439453113207047415438735060852046561280 * 125000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G036082F04LogY * q11EdgeS005G036082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G036082F04LogY * q11EdgeS005G036082F04LogP6) / ((1 : Rat) - (q11EdgeS005G036082F04LogY ^ 2))))) + ((q11EdgeS005G036082F04LogUp - q11EdgeS005G036082F04LogDown) / q11EdgeS005G036082F04LogDown)) + ((q11EdgeS005G036082F04LogK : Rat) * L2.hi)) = N3.frac (371409439717564558878079168812977345131877160408689372380375283009740303302574029804706933794554199423467259578527603642048298493504348737867395612311374061124421486234463691) (125863108553308383506862223046247430826871849588427700810884650579854815542291612001803812968236526847924730609900028662437386809654907933753846651158528000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (125863108553308383506862223046247430826871849588427700810884650579854815542291612001803812968236526847924730609900028662437386809654907933753846651158528000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (3244548798523 : Int) * 125863108553308383506862223046247430826871849588427700810884650579854815542291612001803812968236526847924730609900028662437386809654907933753846651158528000000000000000000000 ≤ (371409439717457756627835717320568087980519875184705054684723904731782948623018924996477241991803053878251646320695625846179130396574332854930182425977658510994363680196235829 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (371409439717457756627835717320568087980519875184705054684723904731782948623018924996477241991803053878251646320695625846179130396574332854930182425977658510994363680196235829 : Int) * 1099511627776 < ((3244548798523 : Int)+1) * 125863108553308383506862223046247430826871849588427700810884650579854815542291612001803812968236526847924730609900028662437386809654907933753846651158528000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G036082F04LogY * q11EdgeS005G036082F04LogH0)) - ((2 : Rat) * ((q11EdgeS005G036082F04LogY * q11EdgeS005G036082F04LogP6) / ((1 : Rat) - (q11EdgeS005G036082F04LogY ^ 2))))) + ((q11EdgeS005G036082F04LogK : Rat) * L2.lo))) = N3.frac (3244548798523) 1099511627776 := root129_rdn_cert (3244548798523 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (125863108553308383506862223046247430826871849588427700810884650579854815542291612001803812968236526847924730609900028662437386809654907933753846651158528000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((3244548798525 : Int)-1) * 125863108553308383506862223046247430826871849588427700810884650579854815542291612001803812968236526847924730609900028662437386809654907933753846651158528000000000000000000000 < (371409439717564558878079168812977345131877160408689372380375283009740303302574029804706933794554199423467259578527603642048298493504348737867395612311374061124421486234463691 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (371409439717564558878079168812977345131877160408689372380375283009740303302574029804706933794554199423467259578527603642048298493504348737867395612311374061124421486234463691 : Int) * 1099511627776 ≤ (3244548798525 : Int) * 125863108553308383506862223046247430826871849588427700810884650579854815542291612001803812968236526847924730609900028662437386809654907933753846651158528000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G036082F04LogY * q11EdgeS005G036082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G036082F04LogY * q11EdgeS005G036082F04LogP6) / ((1 : Rat) - (q11EdgeS005G036082F04LogY ^ 2))))) + ((q11EdgeS005G036082F04LogUp - q11EdgeS005G036082F04LogDown) / q11EdgeS005G036082F04LogDown)) + ((q11EdgeS005G036082F04LogK : Rat) * L2.hi))) = N3.frac (3244548798525) 1099511627776 := root129_rup_cert (3244548798525 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G036082F04LogPositive.lo = N3.frac (3244548798523) (1099511627776) := by simp only [q11EdgeS005G036082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G036082F04LogPositive.hi = N3.frac (3244548798525) (1099511627776) := by simp only [q11EdgeS005G036082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (3244548798523 : Int) * 1099511627776 = (3244548798523 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G036082F04LogY * q11EdgeS005G036082F04LogH0)) - ((2 : Rat) * ((q11EdgeS005G036082F04LogY * q11EdgeS005G036082F04LogP6) / ((1 : Rat) - (q11EdgeS005G036082F04LogY ^ 2))))) + ((q11EdgeS005G036082F04LogK : Rat) * L2.lo))) = q11EdgeS005G036082F04LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (3244548798525 : Int) * 1099511627776 = (3244548798525 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G036082F04LogY * q11EdgeS005G036082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G036082F04LogY * q11EdgeS005G036082F04LogP6) / ((1 : Rat) - (q11EdgeS005G036082F04LogY ^ 2))))) + ((q11EdgeS005G036082F04LogUp - q11EdgeS005G036082F04LogDown) / q11EdgeS005G036082F04LogDown)) + ((q11EdgeS005G036082F04LogK : Rat) * L2.hi))) = q11EdgeS005G036082F04LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G036082F04LogValue : QI := ⟨((3244548798523 : Rat) / 1099511627776), ((3244548798525 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G036082F04LogValue_exact : logI q11EdgeS005G036082F04LogArgument = q11EdgeS005G036082F04LogValue := by
  refine q11LogI082_exact q11EdgeS005G036082F04LogArgument q11EdgeS005G036082F04LogK q11EdgeS005G036082F04LogPositive q11EdgeS005G036082F04LogValue q11EdgeS005G036082F04LogK_exact q11EdgeS005G036082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082F04LogArgument = N3.frac (8822767525480073258055807840929756130338496156041) (461365668752683275891641698903748484426025000000) := by simp only [q11EdgeS005G036082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (461365668752683275891641698903748484426025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 461365668752683275891641698903748484426025000000 < (8822767525480073258055807840929756130338496156041 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G036082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G036082F04LogPositive.lo = N3.frac (3244548798523) (1099511627776) := by simp only [q11EdgeS005G036082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G036082F04LogPositive.hi = N3.frac (3244548798525) (1099511627776) := by simp only [q11EdgeS005G036082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G036082F04LogValue.lo = N3.frac (3244548798523) (1099511627776) := by simp only [q11EdgeS005G036082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G036082F04LogValue.hi = N3.frac (3244548798525) (1099511627776) := by simp only [q11EdgeS005G036082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3244548798523 : Int) * 1099511627776 = (3244548798523 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G036082F04LogPositive.lo = q11EdgeS005G036082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3244548798525 : Int) * 1099511627776 = (3244548798525 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G036082F04LogPositive.hi = q11EdgeS005G036082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G036082F04AtanMagnitude : Rat := ((2967336961118944662634429 : Rat) / 132961966958450000000000)
def q11EdgeS005G036082F04AtanReduced : Rat := ((132961966958450000000000 : Rat) / 2967336961118944662634429)
def q11EdgeS005G036082F04AtanRatio : Rat := ((132961966958450000000000 : Rat) / 2967336961118944662634429)
def q11EdgeS005G036082F04AtanDown : Rat := ((49267484831 : Rat) / 1099511627776)
def q11EdgeS005G036082F04AtanUp : Rat := ((1539608901 : Rat) / 34359738368)
def q11EdgeS005G036082F04AtanIndex : Nat := 0
theorem q11EdgeS005G036082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G036082F04AtanArgument = q11EdgeS005G036082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS005G036082F04AtanArgument = N3.frac (2967336961118944662634429) (132961966958450000000000) := by simp only [q11EdgeS005G036082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (132961966958450000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 132961966958450000000000 ≤ (2967336961118944662634429 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G036082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G036082F04AtanMagnitude = N3.frac (2967336961118944662634429) (132961966958450000000000) := by simp only [q11EdgeS005G036082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (132961966958450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (132961966958450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2967336961118944662634429 : Int) * 132961966958450000000000 = (2967336961118944662634429 : Int) * 132961966958450000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G036082F04AtanArgument = q11EdgeS005G036082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G036082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS005G036082F04AtanMagnitude = q11EdgeS005G036082F04AtanReduced := by
  have hBridge1 : q11EdgeS005G036082F04AtanMagnitude = N3.frac (2967336961118944662634429) (132961966958450000000000) := by simp only [q11EdgeS005G036082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (132961966958450000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 132961966958450000000000 < (2967336961118944662634429 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G036082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (132961966958450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (2967336961118944662634429 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2967336961118944662634429 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 132961966958450000000000 * (2967336961118944662634429 : Int) = (132961966958450000000000 : Int) * 1 * (2967336961118944662634429 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G036082F04AtanMagnitude) = N3.frac (132961966958450000000000) (2967336961118944662634429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G036082F04AtanReduced = N3.frac (132961966958450000000000) (2967336961118944662634429) := by simp only [q11EdgeS005G036082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (2967336961118944662634429 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (2967336961118944662634429 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (132961966958450000000000 : Int) * 2967336961118944662634429 = (132961966958450000000000 : Int) * 2967336961118944662634429 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G036082F04AtanMagnitude) = q11EdgeS005G036082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G036082F04AtanIndex_exact : atIdx q11EdgeS005G036082F04AtanReduced = q11EdgeS005G036082F04AtanIndex := by
  have hBridge1 : q11EdgeS005G036082F04AtanReduced = N3.frac (132961966958450000000000) (2967336961118944662634429) := by simp only [q11EdgeS005G036082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2967336961118944662634429 : Int) := by decide +kernel
  have hInt11 : 0 < (8 : Int) := by decide +kernel
  have hInt12 : (132961966958450000000000 : Int) * 8 < (1 : Int) * 2967336961118944662634429 := by decide +kernel
  have hBridge13 : q11EdgeS005G036082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS005G036082F04AtanIndex]
theorem q11EdgeS005G036082F04AtanRatio_exact : (q11EdgeS005G036082F04AtanReduced - (q11EdgeS005G036082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS005G036082F04AtanReduced * ((q11EdgeS005G036082F04AtanIndex : Rat) / 4)) = q11EdgeS005G036082F04AtanRatio := by
  have hBridge1 : q11EdgeS005G036082F04AtanReduced = N3.frac (132961966958450000000000) (2967336961118944662634429) := by simp only [q11EdgeS005G036082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS005G036082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G036082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS005G036082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G036082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2967336961118944662634429 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2967336961118944662634429 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((132961966958450000000000 : Int) * 1 - (0 : Int) * 2967336961118944662634429) * (2967336961118944662634429 : Int) = (132961966958450000000000 : Int) * 2967336961118944662634429 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeS005G036082F04AtanReduced - ((q11EdgeS005G036082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (132961966958450000000000) (2967336961118944662634429) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2967336961118944662634429 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (132961966958450000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2967336961118944662634429 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeS005G036082F04AtanReduced * ((q11EdgeS005G036082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G036082F04AtanReduced * ((q11EdgeS005G036082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2967336961118944662634429 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2967336961118944662634429 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (132961966958450000000000 : Int) * 1 * (2967336961118944662634429 : Int) = (132961966958450000000000 : Int) * 2967336961118944662634429 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G036082F04AtanReduced - ((q11EdgeS005G036082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G036082F04AtanReduced * ((q11EdgeS005G036082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (132961966958450000000000) (2967336961118944662634429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G036082F04AtanRatio = N3.frac (132961966958450000000000) (2967336961118944662634429) := by simp only [q11EdgeS005G036082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (2967336961118944662634429 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (2967336961118944662634429 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (132961966958450000000000 : Int) * 2967336961118944662634429 = (132961966958450000000000 : Int) * 2967336961118944662634429 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G036082F04AtanReduced - ((q11EdgeS005G036082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G036082F04AtanReduced * ((q11EdgeS005G036082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G036082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G036082F04AtanDown_exact : rdn q11EdgeS005G036082F04AtanRatio = q11EdgeS005G036082F04AtanDown := by
  have hBridge1 : q11EdgeS005G036082F04AtanRatio = N3.frac (132961966958450000000000) (2967336961118944662634429) := by simp only [q11EdgeS005G036082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (2967336961118944662634429 : Nat) := by decide +kernel
  have hInt3 : (49267484831 : Int) * 2967336961118944662634429 ≤ (132961966958450000000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (132961966958450000000000 : Int) * 1099511627776 < ((49267484831 : Int)+1) * 2967336961118944662634429 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G036082F04AtanRatio) = N3.frac (49267484831) 1099511627776 := root129_rdn_cert (49267484831 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G036082F04AtanDown = N3.frac (49267484831) (1099511627776) := by simp only [q11EdgeS005G036082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (49267484831 : Int) * 1099511627776 = (49267484831 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G036082F04AtanRatio) = q11EdgeS005G036082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G036082F04AtanUp_exact : rup q11EdgeS005G036082F04AtanRatio = q11EdgeS005G036082F04AtanUp := by
  have hBridge1 : q11EdgeS005G036082F04AtanRatio = N3.frac (132961966958450000000000) (2967336961118944662634429) := by simp only [q11EdgeS005G036082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (2967336961118944662634429 : Nat) := by decide +kernel
  have hInt3 : ((49267484832 : Int)-1) * 2967336961118944662634429 < (132961966958450000000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (132961966958450000000000 : Int) * 1099511627776 ≤ (49267484832 : Int) * 2967336961118944662634429 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G036082F04AtanRatio) = N3.frac (49267484832) 1099511627776 := root129_rup_cert (49267484832 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G036082F04AtanUp = N3.frac (1539608901) (34359738368) := by simp only [q11EdgeS005G036082F04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (49267484832 : Int) * 34359738368 = (1539608901 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G036082F04AtanRatio) = q11EdgeS005G036082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G036082F04AtanH0 : Rat := ((8941514761117179510639548258770529603146450970487246489633028071694061476257557405387365525999400732292920660705262663156613 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G036082F04AtanH1 : Rat := ((2464097253613542676938652883676091298889312679966461579356320596383847445201825073088912996238453307 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G036082F04AtanH2 : Rat := ((1222671750464047942470887612852944070000820636046352438093255569880264357893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G036082F04AtanH3 : Rat := ((144463083889811387271065444635188977514558944029375 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G036082F04AtanH4 : Rat := ((13276338450206765585880887 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G036082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G036082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G036082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G036082F04AtanP1 : Rat := ((2427285061572815098561 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G036082F04AtanP2 : Rat := ((5891712770134544784232832931581448144270721 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G036082F04AtanP3 : Rat := ((14300866394025369545921545328347682859810567611358524597081532481 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G036082F04AtanP4 : Rat := ((34712279365766471346821055171514168222414855117599361301586735600302367182056937859841 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G036082F04AtanP5 : Rat := ((84256597157667228441001784911911618408209410201358827274101212308049858142520920477388927826199674818788801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G036082F04AtanP6 : Rat := ((204514779619764176209401578307290412112472877542798778578924260338460411603435404940345322247601656955398620990792517859458015361 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G036082F04AtanH6_exact : hsum (-q11EdgeS005G036082F04AtanDown ^ 2) 6 0 = q11EdgeS005G036082F04AtanH6 := by
  have hBridge1 : q11EdgeS005G036082F04AtanDown = N3.frac (49267484831) (1099511627776) := by simp only [q11EdgeS005G036082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49267484831 : Int) * (49267484831 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2427285061572815098561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G036082F04AtanDown * q11EdgeS005G036082F04AtanDown) = N3.frac (2427285061572815098561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082F04AtanDown ^ 2) = (q11EdgeS005G036082F04AtanDown * q11EdgeS005G036082F04AtanDown) := pow_two q11EdgeS005G036082F04AtanDown
  have hBridge8 : (q11EdgeS005G036082F04AtanDown ^ 2) = N3.frac (2427285061572815098561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082F04AtanDown ^ 2)) = N3.frac (-2427285061572815098561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2427285061572815098561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082F04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G036082F04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G036082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G036082F04AtanH5_exact : hsum (-q11EdgeS005G036082F04AtanDown ^ 2) 5 1 = q11EdgeS005G036082F04AtanH5 := by
  have hBridge1 : q11EdgeS005G036082F04AtanDown = N3.frac (49267484831) (1099511627776) := by simp only [q11EdgeS005G036082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49267484831 : Int) * (49267484831 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2427285061572815098561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G036082F04AtanDown * q11EdgeS005G036082F04AtanDown) = N3.frac (2427285061572815098561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082F04AtanDown ^ 2) = (q11EdgeS005G036082F04AtanDown * q11EdgeS005G036082F04AtanDown) := pow_two q11EdgeS005G036082F04AtanDown
  have hBridge8 : (q11EdgeS005G036082F04AtanDown ^ 2) = N3.frac (2427285061572815098561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082F04AtanDown ^ 2)) = N3.frac (-2427285061572815098561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2427285061572815098561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082F04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G036082F04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G036082F04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G036082F04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-2427285061572815098561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G036082F04AtanDown ^ 2)) * q11EdgeS005G036082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G036082F04AtanDown ^ 2)) * q11EdgeS005G036082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G036082F04AtanDown ^ 2)) * q11EdgeS005G036082F04AtanH6)) = q11EdgeS005G036082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G036082F04AtanDown ^ 2) 5 0 q11EdgeS005G036082F04AtanH6 q11EdgeS005G036082F04AtanH5 q11EdgeS005G036082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_14e0831c8dadc971 : q11EdgeS005G036082F04AtanH4 = N3.frac (13276338450206765585880887) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G036082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082F04AtanH4_exact : hsum (-q11EdgeS005G036082F04AtanDown ^ 2) 4 2 = q11EdgeS005G036082F04AtanH4 := by
  have hBridge1 : q11EdgeS005G036082F04AtanDown = N3.frac (49267484831) (1099511627776) := by simp only [q11EdgeS005G036082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49267484831 : Int) * (49267484831 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2427285061572815098561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G036082F04AtanDown * q11EdgeS005G036082F04AtanDown) = N3.frac (2427285061572815098561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082F04AtanDown ^ 2) = (q11EdgeS005G036082F04AtanDown * q11EdgeS005G036082F04AtanDown) := pow_two q11EdgeS005G036082F04AtanDown
  have hBridge8 : (q11EdgeS005G036082F04AtanDown ^ 2) = N3.frac (2427285061572815098561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082F04AtanDown ^ 2)) = N3.frac (-2427285061572815098561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2427285061572815098561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082F04AtanH4 = N3.frac (13276338450206765585880887) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_14e0831c8dadc971
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G036082F04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G036082F04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2427285061572815098561 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2427285061572815098561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G036082F04AtanDown ^ 2)) * q11EdgeS005G036082F04AtanH5) = N3.frac (-2427285061572815098561) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2427285061572815098561 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13276338450206765585880887 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G036082F04AtanDown ^ 2)) * q11EdgeS005G036082F04AtanH5)) = N3.frac (13276338450206765585880887) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13276338450206765585880887 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13276338450206765585880887 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G036082F04AtanDown ^ 2)) * q11EdgeS005G036082F04AtanH5)) = q11EdgeS005G036082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G036082F04AtanDown ^ 2) 4 1 q11EdgeS005G036082F04AtanH5 q11EdgeS005G036082F04AtanH4 q11EdgeS005G036082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b2ee50e2c7f1cd51 : q11EdgeS005G036082F04AtanH3 = N3.frac (144463083889811387271065444635188977514558944029375) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G036082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082F04AtanH3_exact : hsum (-q11EdgeS005G036082F04AtanDown ^ 2) 3 3 = q11EdgeS005G036082F04AtanH3 := by
  have hBridge1 : q11EdgeS005G036082F04AtanDown = N3.frac (49267484831) (1099511627776) := by simp only [q11EdgeS005G036082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49267484831 : Int) * (49267484831 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2427285061572815098561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G036082F04AtanDown * q11EdgeS005G036082F04AtanDown) = N3.frac (2427285061572815098561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082F04AtanDown ^ 2) = (q11EdgeS005G036082F04AtanDown * q11EdgeS005G036082F04AtanDown) := pow_two q11EdgeS005G036082F04AtanDown
  have hBridge8 : (q11EdgeS005G036082F04AtanDown ^ 2) = N3.frac (2427285061572815098561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082F04AtanDown ^ 2)) = N3.frac (-2427285061572815098561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2427285061572815098561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082F04AtanH3 = N3.frac (144463083889811387271065444635188977514558944029375) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b2ee50e2c7f1cd51
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G036082F04AtanH4 = N3.frac (13276338450206765585880887) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_14e0831c8dadc971
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2427285061572815098561 : Int) * (13276338450206765585880887 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-32225457992571661585621971960434490196911103607 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G036082F04AtanDown ^ 2)) * q11EdgeS005G036082F04AtanH4) = N3.frac (-32225457992571661585621971960434490196911103607) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-32225457992571661585621971960434490196911103607 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144463083889811387271065444635188977514558944029375 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G036082F04AtanDown ^ 2)) * q11EdgeS005G036082F04AtanH4)) = N3.frac (144463083889811387271065444635188977514558944029375) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144463083889811387271065444635188977514558944029375 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144463083889811387271065444635188977514558944029375 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G036082F04AtanDown ^ 2)) * q11EdgeS005G036082F04AtanH4)) = q11EdgeS005G036082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G036082F04AtanDown ^ 2) 3 2 q11EdgeS005G036082F04AtanH4 q11EdgeS005G036082F04AtanH3 q11EdgeS005G036082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f3ccd97f501b033d : q11EdgeS005G036082F04AtanH2 = N3.frac (1222671750464047942470887612852944070000820636046352438093255569880264357893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G036082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082F04AtanH2_exact : hsum (-q11EdgeS005G036082F04AtanDown ^ 2) 2 4 = q11EdgeS005G036082F04AtanH2 := by
  have hBridge1 : q11EdgeS005G036082F04AtanDown = N3.frac (49267484831) (1099511627776) := by simp only [q11EdgeS005G036082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49267484831 : Int) * (49267484831 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2427285061572815098561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G036082F04AtanDown * q11EdgeS005G036082F04AtanDown) = N3.frac (2427285061572815098561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082F04AtanDown ^ 2) = (q11EdgeS005G036082F04AtanDown * q11EdgeS005G036082F04AtanDown) := pow_two q11EdgeS005G036082F04AtanDown
  have hBridge8 : (q11EdgeS005G036082F04AtanDown ^ 2) = N3.frac (2427285061572815098561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082F04AtanDown ^ 2)) = N3.frac (-2427285061572815098561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2427285061572815098561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082F04AtanH2 = N3.frac (1222671750464047942470887612852944070000820636046352438093255569880264357893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f3ccd97f501b033d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G036082F04AtanH3 = N3.frac (144463083889811387271065444635188977514558944029375) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b2ee50e2c7f1cd51
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2427285061572815098561 : Int) * (144463083889811387271065444635188977514558944029375 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-350653085474479586067511032379692293525140897690299977003505523104229375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G036082F04AtanDown ^ 2)) * q11EdgeS005G036082F04AtanH3) = N3.frac (-350653085474479586067511032379692293525140897690299977003505523104229375) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-350653085474479586067511032379692293525140897690299977003505523104229375 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222671750464047942470887612852944070000820636046352438093255569880264357893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G036082F04AtanDown ^ 2)) * q11EdgeS005G036082F04AtanH3)) = N3.frac (1222671750464047942470887612852944070000820636046352438093255569880264357893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1222671750464047942470887612852944070000820636046352438093255569880264357893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222671750464047942470887612852944070000820636046352438093255569880264357893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G036082F04AtanDown ^ 2)) * q11EdgeS005G036082F04AtanH3)) = q11EdgeS005G036082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G036082F04AtanDown ^ 2) 2 3 q11EdgeS005G036082F04AtanH3 q11EdgeS005G036082F04AtanH2 q11EdgeS005G036082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f9d7659422eebcc3 : q11EdgeS005G036082F04AtanH1 = N3.frac (2464097253613542676938652883676091298889312679966461579356320596383847445201825073088912996238453307) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G036082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082F04AtanH1_exact : hsum (-q11EdgeS005G036082F04AtanDown ^ 2) 1 5 = q11EdgeS005G036082F04AtanH1 := by
  have hBridge1 : q11EdgeS005G036082F04AtanDown = N3.frac (49267484831) (1099511627776) := by simp only [q11EdgeS005G036082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49267484831 : Int) * (49267484831 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2427285061572815098561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G036082F04AtanDown * q11EdgeS005G036082F04AtanDown) = N3.frac (2427285061572815098561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082F04AtanDown ^ 2) = (q11EdgeS005G036082F04AtanDown * q11EdgeS005G036082F04AtanDown) := pow_two q11EdgeS005G036082F04AtanDown
  have hBridge8 : (q11EdgeS005G036082F04AtanDown ^ 2) = N3.frac (2427285061572815098561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082F04AtanDown ^ 2)) = N3.frac (-2427285061572815098561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2427285061572815098561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082F04AtanH1 = N3.frac (2464097253613542676938652883676091298889312679966461579356320596383847445201825073088912996238453307) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f9d7659422eebcc3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G036082F04AtanH2 = N3.frac (1222671750464047942470887612852944070000820636046352438093255569880264357893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f3ccd97f501b033d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2427285061572815098561 : Int) * (1222671750464047942470887612852944070000820636046352438093255569880264357893 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-2967772875108468227597186949741393476811043355472369932512460650816338074814762187608214173291973 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G036082F04AtanDown ^ 2)) * q11EdgeS005G036082F04AtanH2) = N3.frac (-2967772875108468227597186949741393476811043355472369932512460650816338074814762187608214173291973) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-2967772875108468227597186949741393476811043355472369932512460650816338074814762187608214173291973 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2464097253613542676938652883676091298889312679966461579356320596383847445201825073088912996238453307 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G036082F04AtanDown ^ 2)) * q11EdgeS005G036082F04AtanH2)) = N3.frac (2464097253613542676938652883676091298889312679966461579356320596383847445201825073088912996238453307) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2464097253613542676938652883676091298889312679966461579356320596383847445201825073088912996238453307 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2464097253613542676938652883676091298889312679966461579356320596383847445201825073088912996238453307 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G036082F04AtanDown ^ 2)) * q11EdgeS005G036082F04AtanH2)) = q11EdgeS005G036082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G036082F04AtanDown ^ 2) 1 4 q11EdgeS005G036082F04AtanH2 q11EdgeS005G036082F04AtanH1 q11EdgeS005G036082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5547d827ee9bf82f : q11EdgeS005G036082F04AtanH0 = N3.frac (8941514761117179510639548258770529603146450970487246489633028071694061476257557405387365525999400732292920660705262663156613) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G036082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082F04AtanH0_exact : hsum (-q11EdgeS005G036082F04AtanDown ^ 2) 0 6 = q11EdgeS005G036082F04AtanH0 := by
  have hBridge1 : q11EdgeS005G036082F04AtanDown = N3.frac (49267484831) (1099511627776) := by simp only [q11EdgeS005G036082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49267484831 : Int) * (49267484831 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2427285061572815098561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G036082F04AtanDown * q11EdgeS005G036082F04AtanDown) = N3.frac (2427285061572815098561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082F04AtanDown ^ 2) = (q11EdgeS005G036082F04AtanDown * q11EdgeS005G036082F04AtanDown) := pow_two q11EdgeS005G036082F04AtanDown
  have hBridge8 : (q11EdgeS005G036082F04AtanDown ^ 2) = N3.frac (2427285061572815098561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082F04AtanDown ^ 2)) = N3.frac (-2427285061572815098561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2427285061572815098561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082F04AtanH0 = N3.frac (8941514761117179510639548258770529603146450970487246489633028071694061476257557405387365525999400732292920660705262663156613) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5547d827ee9bf82f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G036082F04AtanH1 = N3.frac (2464097253613542676938652883676091298889312679966461579356320596383847445201825073088912996238453307) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f9d7659422eebcc3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2427285061572815098561 : Int) * (2464097253613542676938652883676091298889312679966461579356320596383847445201825073088912996238453307 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-5981066453958752518211672219906541405979601666012982325206598719282534030797334004355623116276853632483830180307401391227 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G036082F04AtanDown ^ 2)) * q11EdgeS005G036082F04AtanH1) = N3.frac (-5981066453958752518211672219906541405979601666012982325206598719282534030797334004355623116276853632483830180307401391227) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-5981066453958752518211672219906541405979601666012982325206598719282534030797334004355623116276853632483830180307401391227 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8941514761117179510639548258770529603146450970487246489633028071694061476257557405387365525999400732292920660705262663156613 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G036082F04AtanDown ^ 2)) * q11EdgeS005G036082F04AtanH1)) = N3.frac (8941514761117179510639548258770529603146450970487246489633028071694061476257557405387365525999400732292920660705262663156613) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8941514761117179510639548258770529603146450970487246489633028071694061476257557405387365525999400732292920660705262663156613 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8941514761117179510639548258770529603146450970487246489633028071694061476257557405387365525999400732292920660705262663156613 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G036082F04AtanDown ^ 2)) * q11EdgeS005G036082F04AtanH1)) = q11EdgeS005G036082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G036082F04AtanDown ^ 2) 0 5 q11EdgeS005G036082F04AtanH1 q11EdgeS005G036082F04AtanH0 q11EdgeS005G036082F04AtanH1_exact hBridge33
theorem q11EdgeS005G036082F04AtanP0_exact : (q11EdgeS005G036082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G036082F04AtanP0 := by
  have hBridge1 : q11EdgeS005G036082F04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G036082F04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G036082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2a9fd29080e972eb : q11EdgeS005G036082F04AtanP1 = N3.frac (2427285061572815098561) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G036082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082F04AtanP1_exact : (q11EdgeS005G036082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G036082F04AtanP1 := by
  have hBridge1 : q11EdgeS005G036082F04AtanP1 = N3.frac (2427285061572815098561) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2a9fd29080e972eb
  have hBridge2 : q11EdgeS005G036082F04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G036082F04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082F04AtanDown = N3.frac (49267484831) (1099511627776) := by simp only [q11EdgeS005G036082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (49267484831 : Int) * (49267484831 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2427285061572815098561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G036082F04AtanDown * q11EdgeS005G036082F04AtanDown) = N3.frac (2427285061572815098561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082F04AtanDown ^ 2) = (q11EdgeS005G036082F04AtanDown * q11EdgeS005G036082F04AtanDown) := pow_two q11EdgeS005G036082F04AtanDown
  have hBridge10 : (q11EdgeS005G036082F04AtanDown ^ 2) = N3.frac (2427285061572815098561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2427285061572815098561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2427285061572815098561 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G036082F04AtanP0 * (q11EdgeS005G036082F04AtanDown ^ 2)) = N3.frac (2427285061572815098561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2427285061572815098561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2427285061572815098561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082F04AtanP0 * (q11EdgeS005G036082F04AtanDown ^ 2)) = q11EdgeS005G036082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082F04AtanDown ^ 2) 0 q11EdgeS005G036082F04AtanP0 q11EdgeS005G036082F04AtanP1 q11EdgeS005G036082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c4ef8e43996f98b4 : q11EdgeS005G036082F04AtanP2 = N3.frac (5891712770134544784232832931581448144270721) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G036082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082F04AtanP2_exact : (q11EdgeS005G036082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G036082F04AtanP2 := by
  have hBridge1 : q11EdgeS005G036082F04AtanP2 = N3.frac (5891712770134544784232832931581448144270721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c4ef8e43996f98b4
  have hBridge2 : q11EdgeS005G036082F04AtanP1 = N3.frac (2427285061572815098561) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2a9fd29080e972eb
  have hBridge3 : q11EdgeS005G036082F04AtanDown = N3.frac (49267484831) (1099511627776) := by simp only [q11EdgeS005G036082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (49267484831 : Int) * (49267484831 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2427285061572815098561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G036082F04AtanDown * q11EdgeS005G036082F04AtanDown) = N3.frac (2427285061572815098561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082F04AtanDown ^ 2) = (q11EdgeS005G036082F04AtanDown * q11EdgeS005G036082F04AtanDown) := pow_two q11EdgeS005G036082F04AtanDown
  have hBridge10 : (q11EdgeS005G036082F04AtanDown ^ 2) = N3.frac (2427285061572815098561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2427285061572815098561 : Int) * (2427285061572815098561 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (5891712770134544784232832931581448144270721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G036082F04AtanP1 * (q11EdgeS005G036082F04AtanDown ^ 2)) = N3.frac (5891712770134544784232832931581448144270721) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5891712770134544784232832931581448144270721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (5891712770134544784232832931581448144270721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082F04AtanP1 * (q11EdgeS005G036082F04AtanDown ^ 2)) = q11EdgeS005G036082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082F04AtanDown ^ 2) 1 q11EdgeS005G036082F04AtanP1 q11EdgeS005G036082F04AtanP2 q11EdgeS005G036082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_312bcef1a2690eb1 : q11EdgeS005G036082F04AtanP3 = N3.frac (14300866394025369545921545328347682859810567611358524597081532481) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G036082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082F04AtanP3_exact : (q11EdgeS005G036082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G036082F04AtanP3 := by
  have hBridge1 : q11EdgeS005G036082F04AtanP3 = N3.frac (14300866394025369545921545328347682859810567611358524597081532481) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_312bcef1a2690eb1
  have hBridge2 : q11EdgeS005G036082F04AtanP2 = N3.frac (5891712770134544784232832931581448144270721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c4ef8e43996f98b4
  have hBridge3 : q11EdgeS005G036082F04AtanDown = N3.frac (49267484831) (1099511627776) := by simp only [q11EdgeS005G036082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (49267484831 : Int) * (49267484831 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2427285061572815098561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G036082F04AtanDown * q11EdgeS005G036082F04AtanDown) = N3.frac (2427285061572815098561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082F04AtanDown ^ 2) = (q11EdgeS005G036082F04AtanDown * q11EdgeS005G036082F04AtanDown) := pow_two q11EdgeS005G036082F04AtanDown
  have hBridge10 : (q11EdgeS005G036082F04AtanDown ^ 2) = N3.frac (2427285061572815098561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5891712770134544784232832931581448144270721 : Int) * (2427285061572815098561 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (14300866394025369545921545328347682859810567611358524597081532481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G036082F04AtanP2 * (q11EdgeS005G036082F04AtanDown ^ 2)) = N3.frac (14300866394025369545921545328347682859810567611358524597081532481) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14300866394025369545921545328347682859810567611358524597081532481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (14300866394025369545921545328347682859810567611358524597081532481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082F04AtanP2 * (q11EdgeS005G036082F04AtanDown ^ 2)) = q11EdgeS005G036082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082F04AtanDown ^ 2) 2 q11EdgeS005G036082F04AtanP2 q11EdgeS005G036082F04AtanP3 q11EdgeS005G036082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5f34141c2988881b : q11EdgeS005G036082F04AtanP4 = N3.frac (34712279365766471346821055171514168222414855117599361301586735600302367182056937859841) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G036082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082F04AtanP4_exact : (q11EdgeS005G036082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G036082F04AtanP4 := by
  have hBridge1 : q11EdgeS005G036082F04AtanP4 = N3.frac (34712279365766471346821055171514168222414855117599361301586735600302367182056937859841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5f34141c2988881b
  have hBridge2 : q11EdgeS005G036082F04AtanP3 = N3.frac (14300866394025369545921545328347682859810567611358524597081532481) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_312bcef1a2690eb1
  have hBridge3 : q11EdgeS005G036082F04AtanDown = N3.frac (49267484831) (1099511627776) := by simp only [q11EdgeS005G036082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (49267484831 : Int) * (49267484831 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2427285061572815098561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G036082F04AtanDown * q11EdgeS005G036082F04AtanDown) = N3.frac (2427285061572815098561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082F04AtanDown ^ 2) = (q11EdgeS005G036082F04AtanDown * q11EdgeS005G036082F04AtanDown) := pow_two q11EdgeS005G036082F04AtanDown
  have hBridge10 : (q11EdgeS005G036082F04AtanDown ^ 2) = N3.frac (2427285061572815098561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14300866394025369545921545328347682859810567611358524597081532481 : Int) * (2427285061572815098561 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (34712279365766471346821055171514168222414855117599361301586735600302367182056937859841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G036082F04AtanP3 * (q11EdgeS005G036082F04AtanDown ^ 2)) = N3.frac (34712279365766471346821055171514168222414855117599361301586735600302367182056937859841) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (34712279365766471346821055171514168222414855117599361301586735600302367182056937859841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (34712279365766471346821055171514168222414855117599361301586735600302367182056937859841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082F04AtanP3 * (q11EdgeS005G036082F04AtanDown ^ 2)) = q11EdgeS005G036082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082F04AtanDown ^ 2) 3 q11EdgeS005G036082F04AtanP3 q11EdgeS005G036082F04AtanP4 q11EdgeS005G036082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9343c981297a6afc : q11EdgeS005G036082F04AtanP5 = N3.frac (84256597157667228441001784911911618408209410201358827274101212308049858142520920477388927826199674818788801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G036082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082F04AtanP5_exact : (q11EdgeS005G036082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G036082F04AtanP5 := by
  have hBridge1 : q11EdgeS005G036082F04AtanP5 = N3.frac (84256597157667228441001784911911618408209410201358827274101212308049858142520920477388927826199674818788801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9343c981297a6afc
  have hBridge2 : q11EdgeS005G036082F04AtanP4 = N3.frac (34712279365766471346821055171514168222414855117599361301586735600302367182056937859841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5f34141c2988881b
  have hBridge3 : q11EdgeS005G036082F04AtanDown = N3.frac (49267484831) (1099511627776) := by simp only [q11EdgeS005G036082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (49267484831 : Int) * (49267484831 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2427285061572815098561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G036082F04AtanDown * q11EdgeS005G036082F04AtanDown) = N3.frac (2427285061572815098561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082F04AtanDown ^ 2) = (q11EdgeS005G036082F04AtanDown * q11EdgeS005G036082F04AtanDown) := pow_two q11EdgeS005G036082F04AtanDown
  have hBridge10 : (q11EdgeS005G036082F04AtanDown ^ 2) = N3.frac (2427285061572815098561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (34712279365766471346821055171514168222414855117599361301586735600302367182056937859841 : Int) * (2427285061572815098561 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (84256597157667228441001784911911618408209410201358827274101212308049858142520920477388927826199674818788801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G036082F04AtanP4 * (q11EdgeS005G036082F04AtanDown ^ 2)) = N3.frac (84256597157667228441001784911911618408209410201358827274101212308049858142520920477388927826199674818788801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (84256597157667228441001784911911618408209410201358827274101212308049858142520920477388927826199674818788801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (84256597157667228441001784911911618408209410201358827274101212308049858142520920477388927826199674818788801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082F04AtanP4 * (q11EdgeS005G036082F04AtanDown ^ 2)) = q11EdgeS005G036082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082F04AtanDown ^ 2) 4 q11EdgeS005G036082F04AtanP4 q11EdgeS005G036082F04AtanP5 q11EdgeS005G036082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_448f446058b30ca0 : q11EdgeS005G036082F04AtanP6 = N3.frac (204514779619764176209401578307290412112472877542798778578924260338460411603435404940345322247601656955398620990792517859458015361) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G036082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082F04AtanP6_exact : (q11EdgeS005G036082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G036082F04AtanP6 := by
  have hBridge1 : q11EdgeS005G036082F04AtanP6 = N3.frac (204514779619764176209401578307290412112472877542798778578924260338460411603435404940345322247601656955398620990792517859458015361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_448f446058b30ca0
  have hBridge2 : q11EdgeS005G036082F04AtanP5 = N3.frac (84256597157667228441001784911911618408209410201358827274101212308049858142520920477388927826199674818788801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9343c981297a6afc
  have hBridge3 : q11EdgeS005G036082F04AtanDown = N3.frac (49267484831) (1099511627776) := by simp only [q11EdgeS005G036082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (49267484831 : Int) * (49267484831 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2427285061572815098561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G036082F04AtanDown * q11EdgeS005G036082F04AtanDown) = N3.frac (2427285061572815098561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082F04AtanDown ^ 2) = (q11EdgeS005G036082F04AtanDown * q11EdgeS005G036082F04AtanDown) := pow_two q11EdgeS005G036082F04AtanDown
  have hBridge10 : (q11EdgeS005G036082F04AtanDown ^ 2) = N3.frac (2427285061572815098561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (84256597157667228441001784911911618408209410201358827274101212308049858142520920477388927826199674818788801 : Int) * (2427285061572815098561 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (204514779619764176209401578307290412112472877542798778578924260338460411603435404940345322247601656955398620990792517859458015361 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G036082F04AtanP5 * (q11EdgeS005G036082F04AtanDown ^ 2)) = N3.frac (204514779619764176209401578307290412112472877542798778578924260338460411603435404940345322247601656955398620990792517859458015361) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (204514779619764176209401578307290412112472877542798778578924260338460411603435404940345322247601656955398620990792517859458015361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (204514779619764176209401578307290412112472877542798778578924260338460411603435404940345322247601656955398620990792517859458015361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082F04AtanP5 * (q11EdgeS005G036082F04AtanDown ^ 2)) = q11EdgeS005G036082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082F04AtanDown ^ 2) 5 q11EdgeS005G036082F04AtanP5 q11EdgeS005G036082F04AtanP6 q11EdgeS005G036082F04AtanP5_exact hBridge19
def q11EdgeS005G036082F04AtanSeries : QI := ⟨((6923321424928119099950995486655343552373155381384871268388028179031880028221386708387051781771278614267751261833424361670378299050210938034013538305654164358249 : Rat) / (45045 * 2 ^ 520)), ((6923321425068738333226165958957961329002938695801607887482935194976933235540489194746531378273850291360809230161482484834072778708303142760857505555743154043799 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G036082F04AtanShifted : QI := ⟨((6923321424928119099950995486655343552373155381384871268388028179031880028221386708387051781771278614267751261833424361670378299050210938034013538305654164358249 : Rat) / (45045 * 2 ^ 520)), ((6923321425068738333226165958957961329002938695801607887482935194976933235540489194746531378273850291360809230161482484834072778708303142760857505555743154043799 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G036082F04AtanPositive : QI := ⟨((4500222719145835913757461348731382736105526556534065825198258537573885513594117889520848932721704874102861922546649276321581503288092370490553568697104230549968517912493655557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4500222719148518012795551720794143586309196726710634619692404146450732612664371957946161195795491423084770906079784617474460746385868122421792684738739878900434168332891093499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS005G036082F04AtanValue : QI := ⟨((838937137409 : Rat) / 549755813888), ((419468568705 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_ae420cab41fa01d4 : q11EdgeS005G036082F04AtanSeries.lo = N3.frac (6923321424928119099950995486655343552373155381384871268388028179031880028221386708387051781771278614267751261833424361670378299050210938034013538305654164358249) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G036082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fa3eed7ed57fda2f : q11EdgeS005G036082F04AtanSeries.hi = N3.frac (6923321425068738333226165958957961329002938695801607887482935194976933235540489194746531378273850291360809230161482484834072778708303142760857505555743154043799) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G036082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082F04AtanSeries_exact : atser q11EdgeS005G036082F04AtanRatio = q11EdgeS005G036082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G036082F04AtanRatio q11EdgeS005G036082F04AtanDown q11EdgeS005G036082F04AtanUp q11EdgeS005G036082F04AtanH0 q11EdgeS005G036082F04AtanP6 q11EdgeS005G036082F04AtanSeries
    q11EdgeS005G036082F04AtanDown_exact q11EdgeS005G036082F04AtanUp_exact q11EdgeS005G036082F04AtanH0_exact q11EdgeS005G036082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082F04AtanDown = N3.frac (49267484831) (1099511627776) := by simp only [q11EdgeS005G036082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G036082F04AtanUp = N3.frac (1539608901) (34359738368) := by simp only [q11EdgeS005G036082F04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G036082F04AtanH0 = N3.frac (8941514761117179510639548258770529603146450970487246489633028071694061476257557405387365525999400732292920660705262663156613) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5547d827ee9bf82f
  have hBridge7 : q11EdgeS005G036082F04AtanP6 = N3.frac (204514779619764176209401578307290412112472877542798778578924260338460411603435404940345322247601656955398620990792517859458015361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_448f446058b30ca0
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (49267484831 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G036082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (49267484831 : Int) * (8941514761117179510639548258770529603146450970487246489633028071694061476257557405387365525999400732292920660705262663156613 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (440525942859503230153937946947669529932854223059965645106953209278784354254300676119033748731227811693331760499983026018939093554837403 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G036082F04AtanDown * q11EdgeS005G036082F04AtanH0) = N3.frac (440525942859503230153937946947669529932854223059965645106953209278784354254300676119033748731227811693331760499983026018939093554837403) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (49267484831 : Int) * (204514779619764176209401578307290412112472877542798778578924260338460411603435404940345322247601656955398620990792517859458015361 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (10075928802632039499193903338841889035462996160238759376922478732522993254566270200386805623735521460180567203222188564309144361679432488991 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G036082F04AtanDown * q11EdgeS005G036082F04AtanP6) = N3.frac (10075928802632039499193903338841889035462996160238759376922478732522993254566270200386805623735521460180567203222188564309144361679432488991) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (10075928802632039499193903338841889035462996160238759376922478732522993254566270200386805623735521460180567203222188564309144361679432488991 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (10075928802632039499193903338841889035462996160238759376922478732522993254566270200386805623735521460180567203222188564309144361679432488991 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G036082F04AtanDown * q11EdgeS005G036082F04AtanP6) / (13 : Rat)) = N3.frac (10075928802632039499193903338841889035462996160238759376922478732522993254566270200386805623735521460180567203222188564309144361679432488991) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((440525942859503230153937946947669529932854223059965645106953209278784354254300676119033748731227811693331760499983026018939093554837403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (10075928802632039499193903338841889035462996160238759376922478732522993254566270200386805623735521460180567203222188564309144361679432488991 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6923321424928119099950995486655343552373155381384871268388028179031880028221386708387051781771278614267751261833424361670378299050210938034013538305654164358249 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G036082F04AtanDown * q11EdgeS005G036082F04AtanH0) - ((q11EdgeS005G036082F04AtanDown * q11EdgeS005G036082F04AtanP6) / (13 : Rat))) = N3.frac (6923321424928119099950995486655343552373155381384871268388028179031880028221386708387051781771278614267751261833424361670378299050210938034013538305654164358249) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((440525942859503230153937946947669529932854223059965645106953209278784354254300676119033748731227811693331760499983026018939093554837403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (10075928802632039499193903338841889035462996160238759376922478732522993254566270200386805623735521460180567203222188564309144361679432488991 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6923321424928119169777182088895377281786905519559162284146591569486482510294164324771395035915531102948314234320588080721709017379977688696383964744121313065879 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G036082F04AtanDown * q11EdgeS005G036082F04AtanH0) + ((q11EdgeS005G036082F04AtanDown * q11EdgeS005G036082F04AtanP6) / (13 : Rat))) = N3.frac (6923321424928119169777182088895377281786905519559162284146591569486482510294164324771395035915531102948314234320588080721709017379977688696383964744121313065879) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1539608901 : Int) * 1099511627776 - (49267484831 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G036082F04AtanUp - q11EdgeS005G036082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((6923321424928119169777182088895377281786905519559162284146591569486482510294164324771395035915531102948314234320588080721709017379977688696383964744121313065879 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6923321425068738333226165958957961329002938695801607887482935194976933235540489194746531378273850291360809230161482484834072778708303142760857505555743154043799 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G036082F04AtanDown * q11EdgeS005G036082F04AtanH0) + ((q11EdgeS005G036082F04AtanDown * q11EdgeS005G036082F04AtanP6) / (13 : Rat))) + (q11EdgeS005G036082F04AtanUp - q11EdgeS005G036082F04AtanDown)) = N3.frac (6923321425068738333226165958957961329002938695801607887482935194976933235540489194746531378273850291360809230161482484834072778708303142760857505555743154043799) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G036082F04AtanSeries.lo = N3.frac (6923321424928119099950995486655343552373155381384871268388028179031880028221386708387051781771278614267751261833424361670378299050210938034013538305654164358249) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ae420cab41fa01d4
  have hBridge52 : q11EdgeS005G036082F04AtanSeries.hi = N3.frac (6923321425068738333226165958957961329002938695801607887482935194976933235540489194746531378273850291360809230161482484834072778708303142760857505555743154043799) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fa3eed7ed57fda2f
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (6923321424928119099950995486655343552373155381384871268388028179031880028221386708387051781771278614267751261833424361670378299050210938034013538305654164358249 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6923321424928119099950995486655343552373155381384871268388028179031880028221386708387051781771278614267751261833424361670378299050210938034013538305654164358249 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G036082F04AtanDown * q11EdgeS005G036082F04AtanH0) - ((q11EdgeS005G036082F04AtanDown * q11EdgeS005G036082F04AtanP6) / (13 : Rat))) = q11EdgeS005G036082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (6923321425068738333226165958957961329002938695801607887482935194976933235540489194746531378273850291360809230161482484834072778708303142760857505555743154043799 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6923321425068738333226165958957961329002938695801607887482935194976933235540489194746531378273850291360809230161482484834072778708303142760857505555743154043799 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G036082F04AtanDown * q11EdgeS005G036082F04AtanH0) + ((q11EdgeS005G036082F04AtanDown * q11EdgeS005G036082F04AtanP6) / (13 : Rat))) + (q11EdgeS005G036082F04AtanUp - q11EdgeS005G036082F04AtanDown)) = q11EdgeS005G036082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_8bde3e00a3577e8c : q11EdgeS005G036082F04AtanShifted.lo = N3.frac (6923321424928119099950995486655343552373155381384871268388028179031880028221386708387051781771278614267751261833424361670378299050210938034013538305654164358249) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G036082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_accb23a3b1479739 : q11EdgeS005G036082F04AtanShifted.hi = N3.frac (6923321425068738333226165958957961329002938695801607887482935194976933235540489194746531378273850291360809230161482484834072778708303142760857505555743154043799) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G036082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082F04AtanShifted_exact : atanS q11EdgeS005G036082F04AtanReduced = q11EdgeS005G036082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G036082F04AtanReduced q11EdgeS005G036082F04AtanRatio q11EdgeS005G036082F04AtanIndex q11EdgeS005G036082F04AtanSeries q11EdgeS005G036082F04AtanShifted
    q11EdgeS005G036082F04AtanIndex_exact q11EdgeS005G036082F04AtanRatio_exact q11EdgeS005G036082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082F04AtanSeries.lo = N3.frac (6923321424928119099950995486655343552373155381384871268388028179031880028221386708387051781771278614267751261833424361670378299050210938034013538305654164358249) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ae420cab41fa01d4
  have hBridge5 : q11EdgeS005G036082F04AtanSeries.hi = N3.frac (6923321425068738333226165958957961329002938695801607887482935194976933235540489194746531378273850291360809230161482484834072778708303142760857505555743154043799) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fa3eed7ed57fda2f
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (6923321424928119099950995486655343552373155381384871268388028179031880028221386708387051781771278614267751261833424361670378299050210938034013538305654164358249 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6923321424928119099950995486655343552373155381384871268388028179031880028221386708387051781771278614267751261833424361670378299050210938034013538305654164358249 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS005G036082F04AtanSeries.lo) = N3.frac (6923321424928119099950995486655343552373155381384871268388028179031880028221386708387051781771278614267751261833424361670378299050210938034013538305654164358249) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (6923321425068738333226165958957961329002938695801607887482935194976933235540489194746531378273850291360809230161482484834072778708303142760857505555743154043799 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6923321425068738333226165958957961329002938695801607887482935194976933235540489194746531378273850291360809230161482484834072778708303142760857505555743154043799 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS005G036082F04AtanSeries.hi) = N3.frac (6923321425068738333226165958957961329002938695801607887482935194976933235540489194746531378273850291360809230161482484834072778708303142760857505555743154043799) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS005G036082F04AtanShifted.lo = N3.frac (6923321424928119099950995486655343552373155381384871268388028179031880028221386708387051781771278614267751261833424361670378299050210938034013538305654164358249) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8bde3e00a3577e8c
  have hBridge17 : q11EdgeS005G036082F04AtanShifted.hi = N3.frac (6923321425068738333226165958957961329002938695801607887482935194976933235540489194746531378273850291360809230161482484834072778708303142760857505555743154043799) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_accb23a3b1479739
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (6923321424928119099950995486655343552373155381384871268388028179031880028221386708387051781771278614267751261833424361670378299050210938034013538305654164358249 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6923321424928119099950995486655343552373155381384871268388028179031880028221386708387051781771278614267751261833424361670378299050210938034013538305654164358249 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS005G036082F04AtanSeries.lo) = q11EdgeS005G036082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (6923321425068738333226165958957961329002938695801607887482935194976933235540489194746531378273850291360809230161482484834072778708303142760857505555743154043799 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6923321425068738333226165958957961329002938695801607887482935194976933235540489194746531378273850291360809230161482484834072778708303142760857505555743154043799 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS005G036082F04AtanSeries.hi) = q11EdgeS005G036082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS005G036082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_10d0a6a60ee00ca9 : q11EdgeS005G036082F04AtanPositive.lo = N3.frac (4500222719145835913757461348731382736105526556534065825198258537573885513594117889520848932721704874102861922546649276321581503288092370490553568697104230549968517912493655557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G036082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_11a800e32b0af722 : q11EdgeS005G036082F04AtanPositive.hi = N3.frac (4500222719148518012795551720794143586309196726710634619692404146450732612664371957946161195795491423084770906079784617474460746385868122421792684738739878900434168332891093499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G036082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082F04AtanPositive_exact : atanP q11EdgeS005G036082F04AtanMagnitude = q11EdgeS005G036082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G036082F04AtanMagnitude q11EdgeS005G036082F04AtanReduced q11EdgeS005G036082F04AtanShifted q11EdgeS005G036082F04AtanPositive
    q11EdgeS005G036082F04AtanReduced_exact q11EdgeS005G036082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082F04AtanMagnitude = N3.frac (2967336961118944662634429) (132961966958450000000000) := by simp only [q11EdgeS005G036082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (132961966958450000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 132961966958450000000000 < (2967336961118944662634429 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G036082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G036082F04AtanShifted.lo = N3.frac (6923321424928119099950995486655343552373155381384871268388028179031880028221386708387051781771278614267751261833424361670378299050210938034013538305654164358249) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8bde3e00a3577e8c
  have hBridge24 : q11EdgeS005G036082F04AtanShifted.hi = N3.frac (6923321425068738333226165958957961329002938695801607887482935194976933235540489194746531378273850291360809230161482484834072778708303142760857505555743154043799) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_accb23a3b1479739
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (6923321425068738333226165958957961329002938695801607887482935194976933235540489194746531378273850291360809230161482484834072778708303142760857505555743154043799 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4500222719145835913757461348731382736105526556534065825198258537573885513594117889520848932721704874102861922546649276321581503288092370490553568697104230549968517912493655557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G036082F04AtanShifted.hi) = N3.frac (4500222719145835913757461348731382736105526556534065825198258537573885513594117889520848932721704874102861922546649276321581503288092370490553568697104230549968517912493655557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (6923321424928119099950995486655343552373155381384871268388028179031880028221386708387051781771278614267751261833424361670378299050210938034013538305654164358249 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4500222719148518012795551720794143586309196726710634619692404146450732612664371957946161195795491423084770906079784617474460746385868122421792684738739878900434168332891093499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G036082F04AtanShifted.lo) = N3.frac (4500222719148518012795551720794143586309196726710634619692404146450732612664371957946161195795491423084770906079784617474460746385868122421792684738739878900434168332891093499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G036082F04AtanPositive.lo = N3.frac (4500222719145835913757461348731382736105526556534065825198258537573885513594117889520848932721704874102861922546649276321581503288092370490553568697104230549968517912493655557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_10d0a6a60ee00ca9
  have hBridge46 : q11EdgeS005G036082F04AtanPositive.hi = N3.frac (4500222719148518012795551720794143586309196726710634619692404146450732612664371957946161195795491423084770906079784617474460746385868122421792684738739878900434168332891093499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_11a800e32b0af722
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4500222719145835913757461348731382736105526556534065825198258537573885513594117889520848932721704874102861922546649276321581503288092370490553568697104230549968517912493655557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4500222719145835913757461348731382736105526556534065825198258537573885513594117889520848932721704874102861922546649276321581503288092370490553568697104230549968517912493655557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G036082F04AtanShifted.hi) = q11EdgeS005G036082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4500222719148518012795551720794143586309196726710634619692404146450732612664371957946161195795491423084770906079784617474460746385868122421792684738739878900434168332891093499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4500222719148518012795551720794143586309196726710634619692404146450732612664371957946161195795491423084770906079784617474460746385868122421792684738739878900434168332891093499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G036082F04AtanShifted.lo) = q11EdgeS005G036082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G036082F04AtanValue_exact : atanI q11EdgeS005G036082F04AtanArgument = q11EdgeS005G036082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G036082F04AtanArgument q11EdgeS005G036082F04AtanMagnitude q11EdgeS005G036082F04AtanPositive q11EdgeS005G036082F04AtanValue
    q11EdgeS005G036082F04AtanMagnitude_exact q11EdgeS005G036082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082F04AtanArgument = N3.frac (2967336961118944662634429) (132961966958450000000000) := by simp only [q11EdgeS005G036082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (132961966958450000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 132961966958450000000000 ≤ (2967336961118944662634429 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G036082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G036082F04AtanPositive.lo = N3.frac (4500222719145835913757461348731382736105526556534065825198258537573885513594117889520848932721704874102861922546649276321581503288092370490553568697104230549968517912493655557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_10d0a6a60ee00ca9
  have hBridge10 : q11EdgeS005G036082F04AtanPositive.hi = N3.frac (4500222719148518012795551720794143586309196726710634619692404146450732612664371957946161195795491423084770906079784617474460746385868122421792684738739878900434168332891093499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_11a800e32b0af722
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1677874274818 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4500222719145835913757461348731382736105526556534065825198258537573885513594117889520848932721704874102861922546649276321581503288092370490553568697104230549968517912493655557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1585011437754721240943832844087126989119178622002098510007593828682424772856913212533547084430762443112344229186710879529847860261790474129424150998641424320112748749737951232 rfl
  have hInt13 : (4500222719145835913757461348731382736105526556534065825198258537573885513594117889520848932721704874102861922546649276321581503288092370490553568697104230549968517912493655557 : Int) * 1099511627776 < ((1677874274818 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1363986160898912969751049753784857087112794197278098558837903364835382164324058093960790941745644612064889584543807988442355966160397676472319519506627414079887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS005G036082F04AtanPositive.lo) = N3.frac (1677874274818) 1099511627776 := root129_rdn_cert (1677874274818 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1677874274820 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4500222719148518012795551720794143586309196726710634619692404146450732612664371957946161195795491423084770906079784617474460746385868122421792684738739878900434168332891093499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1585012918328275843568607486258232853141290371425966359706885652563204791877513359392594725326657448330328999371529059155873764778698427149845987822989207225878453218101428223 rfl
  have hInt17 : (4500222719148518012795551720794143586309196726710634619692404146450732612664371957946161195795491423084770906079784617474460746385868122421792684738739878900434168332891093499 : Int) * 1099511627776 ≤ (1677874274820 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1363984680325358367126275111613751223090682447854230709138611540954602145303457947101743300849749606846904814358989808816330061643489723451897682682279631174121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS005G036082F04AtanPositive.hi) = N3.frac (1677874274820) 1099511627776 := root129_rup_cert (1677874274820 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G036082F04AtanValue.lo = N3.frac (838937137409) (549755813888) := by simp only [q11EdgeS005G036082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G036082F04AtanValue.hi = N3.frac (419468568705) (274877906944) := by simp only [q11EdgeS005G036082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1677874274818 : Int) * 549755813888 = (838937137409 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G036082F04AtanPositive.lo) = q11EdgeS005G036082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1677874274820 : Int) * 274877906944 = (419468568705 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G036082F04AtanPositive.hi) = q11EdgeS005G036082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G036082F04 : EV := ⟨⟨((1306098929963 : Rat) / 549755813888), ((653049464983 : Rat) / 274877906944)⟩, ⟨((3244548798523 : Rat) / 2199023255552), ((3244548798525 : Rat) / 2199023255552)⟩, ⟨((838937137409 : Rat) / 549755813888), ((419468568705 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS005G036082F04AtU_exact : edge q11EdgeS005G036082F04U q11EdgeS005G036082Y = q11EdgeS005G036082F04 := by
  refine q11Edge082_exact q11EdgeS005G036082F04U q11EdgeS005G036082Y q11EdgeS005G036082F04LogArgument q11EdgeS005G036082F04AtanArgument q11EdgeS005G036082F04LogValue q11EdgeS005G036082F04AtanValue q11EdgeS005G036082F04
    q11EdgeS005G036082F04LogArgument_exact q11EdgeS005G036082F04AtanArgument_exact q11EdgeS005G036082F04LogValue_exact q11EdgeS005G036082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082F04U = N3.frac (2967336961118944662634429) (679239036534770486605000) := by simp only [q11EdgeS005G036082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G036082Y = N3.frac (26592393391690000000) (135847807306954097321) := by simp only [q11EdgeS005G036082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (679239036534770486605000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 679239036534770486605000 ≤ (2967336961118944662634429 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G036082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (135847807306954097321 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 135847807306954097321 ≤ (26592393391690000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G036082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G036082F04LogValue.lo = N3.frac (3244548798523) (1099511627776) := by simp only [q11EdgeS005G036082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G036082F04LogValue.hi = N3.frac (3244548798525) (1099511627776) := by simp only [q11EdgeS005G036082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (3244548798523 : Int) * (2199023255552 : Int) = (3244548798523 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082F04LogValue.lo) = N3.frac (3244548798523) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (3244548798525 : Int) * (2199023255552 : Int) = (3244548798525 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082F04LogValue.hi) = N3.frac (3244548798525) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G036082F04AtanValue.lo = N3.frac (838937137409) (549755813888) := by simp only [q11EdgeS005G036082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G036082F04AtanValue.hi = N3.frac (419468568705) (274877906944) := by simp only [q11EdgeS005G036082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((3244548798523 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1045525542971 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082F04LogValue.lo) - (1 : Rat)) = N3.frac (1045525542971) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1493662437418694864299254307880960000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2967336961118944662634429 : Int) * (1045525542971 : Int) * (1493662437418694864299254307880960000 : Int) = (3102426587451801734115363795503548559 : Int) * 679239036534770486605000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G036082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082F04LogValue.lo) - (1 : Rat))) = N3.frac (3102426587451801734115363795503548559) (1493662437418694864299254307880960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (583461889616677681366896214016 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (26592393391690000000 : Int) * (838937137409 : Int) * (583461889616677681366896214016 : Int) = (174291768663112633505712578125 : Int) * 135847807306954097321 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G036082Y * q11EdgeS005G036082F04AtanValue.lo) = N3.frac (174291768663112633505712578125) (583461889616677681366896214016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1493662437418694864299254307880960000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (583461889616677681366896214016 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (1493662437418694864299254307880960000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((3102426587451801734115363795503548559 : Int) * 583461889616677681366896214016 + (174291768663112633505712578125 : Int) * 1493662437418694864299254307880960000) * (1493662437418694864299254307880960000 : Int) = (3548613515229370075889987995503548559 : Int) * 1493662437418694864299254307880960000 * 583461889616677681366896214016 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G036082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G036082Y * q11EdgeS005G036082F04AtanValue.lo)) = N3.frac (3548613515229370075889987995503548559) (1493662437418694864299254307880960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((3244548798525 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1045525542973 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082F04LogValue.hi) - (1 : Rat)) = N3.frac (1045525542973) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (1493662437418694864299254307880960000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (2967336961118944662634429 : Int) * (1045525542973 : Int) * (1493662437418694864299254307880960000 : Int) = (3102426587457736408037601684828817417 : Int) * 679239036534770486605000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G036082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082F04LogValue.hi) - (1 : Rat))) = N3.frac (3102426587457736408037601684828817417) (1493662437418694864299254307880960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (291730944808338840683448107008 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (26592393391690000000 : Int) * (419468568705 : Int) * (291730944808338840683448107008 : Int) = (87145884331660193289542578125 : Int) * 135847807306954097321 * 274877906944 := by decide +kernel
  have hBridge72 : (q11EdgeS005G036082Y * q11EdgeS005G036082F04AtanValue.hi) = N3.frac (87145884331660193289542578125) (291730944808338840683448107008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1493662437418694864299254307880960000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (291730944808338840683448107008 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1493662437418694864299254307880960000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((3102426587457736408037601684828817417 : Int) * 291730944808338840683448107008 + (87145884331660193289542578125 : Int) * 1493662437418694864299254307880960000) * (1493662437418694864299254307880960000 : Int) = (3548613515235836597680059684828817417 : Int) * 1493662437418694864299254307880960000 * 291730944808338840683448107008 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G036082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G036082Y * q11EdgeS005G036082F04AtanValue.hi)) = N3.frac (3548613515235836597680059684828817417) (1493662437418694864299254307880960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1493662437418694864299254307880960000 : Nat) := by decide +kernel
  have hInt79 : (2612197859926 : Int) * 1493662437418694864299254307880960000 ≤ (3548613515229370075889987995503548559 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (3548613515229370075889987995503548559 : Int) * 1099511627776 < ((2612197859926 : Int)+1) * 1493662437418694864299254307880960000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G036082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G036082Y * q11EdgeS005G036082F04AtanValue.lo))) = N3.frac (2612197859926) 1099511627776 := root129_rdn_cert (2612197859926 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1493662437418694864299254307880960000 : Nat) := by decide +kernel
  have hInt83 : ((2612197859932 : Int)-1) * 1493662437418694864299254307880960000 < (3548613515235836597680059684828817417 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (3548613515235836597680059684828817417 : Int) * 1099511627776 ≤ (2612197859932 : Int) * 1493662437418694864299254307880960000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G036082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G036082Y * q11EdgeS005G036082F04AtanValue.hi))) = N3.frac (2612197859932) 1099511627776 := root129_rup_cert (2612197859932 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G036082F04.g.lo = N3.frac (1306098929963) (549755813888) := by simp only [q11EdgeS005G036082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (2612197859926 : Int) * 549755813888 = (1306098929963 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G036082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G036082Y * q11EdgeS005G036082F04AtanValue.lo))) = q11EdgeS005G036082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G036082F04.g.hi = N3.frac (653049464983) (274877906944) := by simp only [q11EdgeS005G036082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (2612197859932 : Int) * 274877906944 = (653049464983 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G036082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G036082Y * q11EdgeS005G036082F04AtanValue.hi))) = q11EdgeS005G036082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G036082F04.l.lo = N3.frac (3244548798523) (2199023255552) := by simp only [q11EdgeS005G036082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (3244548798523 : Int) * 2199023255552 = (3244548798523 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082F04LogValue.lo) = q11EdgeS005G036082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G036082F04.l.hi = N3.frac (3244548798525) (2199023255552) := by simp only [q11EdgeS005G036082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (3244548798525 : Int) * 2199023255552 = (3244548798525 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082F04LogValue.hi) = q11EdgeS005G036082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G036082F04.a.lo = N3.frac (838937137409) (549755813888) := by simp only [q11EdgeS005G036082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (838937137409 : Int) * 549755813888 = (838937137409 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G036082F04AtanValue.lo = q11EdgeS005G036082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G036082F04.a.hi = N3.frac (419468568705) (274877906944) := by simp only [q11EdgeS005G036082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (419468568705 : Int) * 274877906944 = (419468568705 : Int) * 274877906944 := by decide +kernel
  have hBridge115 : q11EdgeS005G036082F04AtanValue.hi = q11EdgeS005G036082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G036082F04_exact : edge (q11EdgeS005G036082X + frequencyEdge 4) q11EdgeS005G036082Y = q11EdgeS005G036082F04 := by
  rw [q11EdgeS005G036082F04U_exact]
  exact q11EdgeS005G036082F04AtU_exact

end Li2Lean.P0.Q11Data
end
