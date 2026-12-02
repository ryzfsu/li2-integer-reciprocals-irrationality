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

def q11EdgeS005G036082F01U : Rat := ((929619851514633202819429 : Rat) / 679239036534770486605000)
def q11EdgeS005G036082F01LogArgument : Rat := ((881871952987548633458174469714341544834779886041 : Rat) / 461365668752683275891641698903748484426025000000)
def q11EdgeS005G036082F01AtanArgument : Rat := ((929619851514633202819429 : Rat) / 132961966958450000000000)
theorem q11EdgeS005G036082F01U_exact : q11EdgeS005G036082X + frequencyEdge 1 = q11EdgeS005G036082F01U := by
  have hBridge1 : q11EdgeS005G036082X = N3.frac (-89238703287522527088071) (679239036534770486605000) := by simp only [q11EdgeS005G036082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-89238703287522527088071 : Int) * 2 + (3 : Int) * 679239036534770486605000) * (679239036534770486605000 : Int) = (929619851514633202819429 : Int) * 679239036534770486605000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G036082X + frequencyEdge 1) = N3.frac (929619851514633202819429) (679239036534770486605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G036082F01U = N3.frac (929619851514633202819429) (679239036534770486605000) := by simp only [q11EdgeS005G036082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (929619851514633202819429 : Int) * 679239036534770486605000 = (929619851514633202819429 : Int) * 679239036534770486605000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G036082X + frequencyEdge 1) = q11EdgeS005G036082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G036082F01LogArgument_exact : q11EdgeS005G036082F01U ^ 2 + q11EdgeS005G036082Y ^ 2 = q11EdgeS005G036082F01LogArgument := by
  have hBridge1 : q11EdgeS005G036082F01U = N3.frac (929619851514633202819429) (679239036534770486605000) := by simp only [q11EdgeS005G036082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (461365668752683275891641698903748484426025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (929619851514633202819429 : Int) * (929619851514633202819429 : Int) * (461365668752683275891641698903748484426025000000 : Int) = (864193068330088683914148067214341544834779886041 : Int) * 679239036534770486605000 * 679239036534770486605000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082F01U * q11EdgeS005G036082F01U) = N3.frac (864193068330088683914148067214341544834779886041) (461365668752683275891641698903748484426025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082F01U ^ 2) = (q11EdgeS005G036082F01U * q11EdgeS005G036082F01U) := pow_two q11EdgeS005G036082F01U
  have hBridge8 : (q11EdgeS005G036082F01U ^ 2) = N3.frac (864193068330088683914148067214341544834779886041) (461365668752683275891641698903748484426025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((864193068330088683914148067214341544834779886041 : Int) * 18454626750107331035665667956149939377041 + (707155386298397981761056100000000000000 : Int) * 461365668752683275891641698903748484426025000000) * (461365668752683275891641698903748484426025000000 : Int) = (881871952987548633458174469714341544834779886041 : Int) * 461365668752683275891641698903748484426025000000 * 18454626750107331035665667956149939377041 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G036082F01U ^ 2) + (q11EdgeS005G036082Y ^ 2)) = N3.frac (881871952987548633458174469714341544834779886041) (461365668752683275891641698903748484426025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G036082F01LogArgument = N3.frac (881871952987548633458174469714341544834779886041) (461365668752683275891641698903748484426025000000) := by simp only [q11EdgeS005G036082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (461365668752683275891641698903748484426025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (461365668752683275891641698903748484426025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (881871952987548633458174469714341544834779886041 : Int) * 461365668752683275891641698903748484426025000000 = (881871952987548633458174469714341544834779886041 : Int) * 461365668752683275891641698903748484426025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G036082F01U ^ 2) + (q11EdgeS005G036082Y ^ 2)) = q11EdgeS005G036082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G036082F01AtanArgument_exact : q11EdgeS005G036082F01U / q11EdgeS005G036082Y = q11EdgeS005G036082F01AtanArgument := by
  have hBridge1 : q11EdgeS005G036082F01U = N3.frac (929619851514633202819429) (679239036534770486605000) := by simp only [q11EdgeS005G036082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082Y = N3.frac (26592393391690000000) (135847807306954097321) := by simp only [q11EdgeS005G036082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (132961966958450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (26592393391690000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (929619851514633202819429 : Int) * 135847807306954097321 * (132961966958450000000000 : Int) = (929619851514633202819429 : Int) * 679239036534770486605000 * (26592393391690000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082F01U / q11EdgeS005G036082Y) = N3.frac (929619851514633202819429) (132961966958450000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G036082F01AtanArgument = N3.frac (929619851514633202819429) (132961966958450000000000) := by simp only [q11EdgeS005G036082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (132961966958450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (132961966958450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (929619851514633202819429 : Int) * 132961966958450000000000 = (929619851514633202819429 : Int) * 132961966958450000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G036082F01U / q11EdgeS005G036082Y) = q11EdgeS005G036082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G036082F01LogK : Int := 1
def q11EdgeS005G036082F01LogDown : Rat := ((1050824250903 : Rat) / 1099511627776)
def q11EdgeS005G036082F01LogUp : Rat := ((131353031363 : Rat) / 137438953472)
def q11EdgeS005G036082F01LogY : Rat := ((-48687376873 : Rat) / 2150335878679)
theorem q11EdgeS005G036082F01LogK_exact : logRed q11EdgeS005G036082F01LogArgument = q11EdgeS005G036082F01LogK := by
  have hBridge1 : q11EdgeS005G036082F01LogArgument = N3.frac (881871952987548633458174469714341544834779886041) (461365668752683275891641698903748484426025000000) := by simp only [q11EdgeS005G036082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (461365668752683275891641698903748484426025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-118296164126320080055472633618433271890768708439 : Int) * 881871952987548633458174469714341544834779886041 + (226115804348970098168099712252057866787152000607 : Int) * 461365668752683275891641698903748484426025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G036082F01LogArgument.num = (881871952987548633458174469714341544834779886041 : Int) ∧ q11EdgeS005G036082F01LogArgument.den = (461365668752683275891641698903748484426025000000 : Nat) := N3.canonical hInt2 (-118296164126320080055472633618433271890768708439) (226115804348970098168099712252057866787152000607) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 159 ≤ 881871952987548633458174469714341544834779886041 := by decide +kernel
  have hInt6 : (881871952987548633458174469714341544834779886041 : Nat) < 2 ^ (159 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 881871952987548633458174469714341544834779886041 = 159 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 158 ≤ 461365668752683275891641698903748484426025000000 := by decide +kernel
  have hInt9 : (461365668752683275891641698903748484426025000000 : Nat) < 2 ^ (158 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 461365668752683275891641698903748484426025000000 = 158 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (461365668752683275891641698903748484426025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (922731337505366551783283397807496968852050000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (881871952987548633458174469714341544834779886041 : Int) * 1 * (922731337505366551783283397807496968852050000000 : Int) = (881871952987548633458174469714341544834779886041 : Int) * 461365668752683275891641698903748484426025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G036082F01LogArgument / pow2z (1 : Int)) = N3.frac (881871952987548633458174469714341544834779886041) (922731337505366551783283397807496968852050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (922731337505366551783283397807496968852050000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (881871952987548633458174469714341544834779886041 : Int) * 3 ≤ (4 : Int) * 922731337505366551783283397807496968852050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G036082F01LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (922731337505366551783283397807496968852050000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 922731337505366551783283397807496968852050000000 ≤ (881871952987548633458174469714341544834779886041 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G036082F01LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (159 : Int) - 158 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G036082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G036082F01LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 881871952987548633458174469714341544834779886041 : Int) - (Nat.log2 461365668752683275891641698903748484426025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G036082F01LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G036082F01LogDown_exact : rdn (q11EdgeS005G036082F01LogArgument / pow2z q11EdgeS005G036082F01LogK) = q11EdgeS005G036082F01LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G036082F01LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G036082F01LogK]
  have hBridge8 : pow2z q11EdgeS005G036082F01LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082F01LogArgument = N3.frac (881871952987548633458174469714341544834779886041) (461365668752683275891641698903748484426025000000) := by simp only [q11EdgeS005G036082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (461365668752683275891641698903748484426025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (922731337505366551783283397807496968852050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (881871952987548633458174469714341544834779886041 : Int) * 1 * (922731337505366551783283397807496968852050000000 : Int) = (881871952987548633458174469714341544834779886041 : Int) * 461365668752683275891641698903748484426025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082F01LogArgument / pow2z q11EdgeS005G036082F01LogK) = N3.frac (881871952987548633458174469714341544834779886041) (922731337505366551783283397807496968852050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (922731337505366551783283397807496968852050000000 : Nat) := by decide +kernel
  have hInt17 : (1050824250903 : Int) * 922731337505366551783283397807496968852050000000 ≤ (881871952987548633458174469714341544834779886041 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (881871952987548633458174469714341544834779886041 : Int) * 1099511627776 < ((1050824250903 : Int)+1) * 922731337505366551783283397807496968852050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G036082F01LogArgument / pow2z q11EdgeS005G036082F01LogK)) = N3.frac (1050824250903) 1099511627776 := root129_rdn_cert (1050824250903 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G036082F01LogDown = N3.frac (1050824250903) (1099511627776) := by simp only [q11EdgeS005G036082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1050824250903 : Int) * 1099511627776 = (1050824250903 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G036082F01LogArgument / pow2z q11EdgeS005G036082F01LogK)) = q11EdgeS005G036082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G036082F01LogUp_exact : rup (q11EdgeS005G036082F01LogArgument / pow2z q11EdgeS005G036082F01LogK) = q11EdgeS005G036082F01LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G036082F01LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G036082F01LogK]
  have hBridge8 : pow2z q11EdgeS005G036082F01LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082F01LogArgument = N3.frac (881871952987548633458174469714341544834779886041) (461365668752683275891641698903748484426025000000) := by simp only [q11EdgeS005G036082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (461365668752683275891641698903748484426025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (922731337505366551783283397807496968852050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (881871952987548633458174469714341544834779886041 : Int) * 1 * (922731337505366551783283397807496968852050000000 : Int) = (881871952987548633458174469714341544834779886041 : Int) * 461365668752683275891641698903748484426025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082F01LogArgument / pow2z q11EdgeS005G036082F01LogK) = N3.frac (881871952987548633458174469714341544834779886041) (922731337505366551783283397807496968852050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (922731337505366551783283397807496968852050000000 : Nat) := by decide +kernel
  have hInt17 : ((1050824250904 : Int)-1) * 922731337505366551783283397807496968852050000000 < (881871952987548633458174469714341544834779886041 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (881871952987548633458174469714341544834779886041 : Int) * 1099511627776 ≤ (1050824250904 : Int) * 922731337505366551783283397807496968852050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G036082F01LogArgument / pow2z q11EdgeS005G036082F01LogK)) = N3.frac (1050824250904) 1099511627776 := root129_rup_cert (1050824250904 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G036082F01LogUp = N3.frac (131353031363) (137438953472) := by simp only [q11EdgeS005G036082F01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1050824250904 : Int) * 137438953472 = (131353031363 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G036082F01LogArgument / pow2z q11EdgeS005G036082F01LogK)) = q11EdgeS005G036082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G036082F01LogY_exact : logCoordinate q11EdgeS005G036082F01LogDown = q11EdgeS005G036082F01LogY := by
  have hBridge1 : q11EdgeS005G036082F01LogDown = N3.frac (1050824250903) (1099511627776) := by simp only [q11EdgeS005G036082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1050824250903 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-48687376873 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G036082F01LogDown - (1 : Rat)) = N3.frac (-48687376873) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1050824250903 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2150335878679 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G036082F01LogDown + (1 : Rat)) = N3.frac (2150335878679) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2150335878679 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2150335878679 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-48687376873 : Int) * 1099511627776 * (2150335878679 : Int) = (-48687376873 : Int) * 1099511627776 * (2150335878679 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G036082F01LogDown - (1 : Rat)) / (q11EdgeS005G036082F01LogDown + (1 : Rat))) = N3.frac (-48687376873) (2150335878679) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G036082F01LogDown = ((q11EdgeS005G036082F01LogDown - (1 : Rat)) / (q11EdgeS005G036082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G036082F01LogDown = N3.frac (-48687376873) (2150335878679) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G036082F01LogY = N3.frac (-48687376873) (2150335878679) := by simp only [q11EdgeS005G036082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2150335878679 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2150335878679 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-48687376873 : Int) * 2150335878679 = (-48687376873 : Int) * 2150335878679 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G036082F01LogDown = q11EdgeS005G036082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G036082F01LogH0 : Rat := ((7325554124531149541574505366650385741343668083635501186143214998499766107164844080966369296178183511047585916774838139139435308 : Rat) / 7324302140584006585758200179487318590242169488673969650533216116491496969968622283061873256002064878081380538990524731461861465)
def q11EdgeS005G036082F01LogH1 : Rat := ((528160608058959019241001276528893266773319662960121746049167707727628696918903193646077773493015944867 : Rat) / 1583994425760700095539099227287702722135398873416815949853784676957971845191636924411176126005273361865)
def q11EdgeS005G036082F01LogH2 : Rat := ((68537791410303731709916187067625479514169403633830359208283294415808843237728 : Rat) / 342563467847451569655943569729478603652648536734447671312626144200165169886265)
def q11EdgeS005G036082F01LogH3 : Rat := ((2117549653129556053962415249404001371743177987695055 : Rat) / 14816937180484806025258592478555293513083951490574933)
def q11EdgeS005G036082F01LogH4 : Rat := ((50884722448477018891958612 : Rat) / 457770494722284513671719059)
def q11EdgeS005G036082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G036082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G036082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G036082F01LogP1 : Rat := ((2370460666773535258129 : Rat) / 4623944391134187006785041)
def q11EdgeS005G036082F01LogP2 : Rat := ((5619083772720433362916259303396698660580641 : Rat) / 21380861732301307395755544702099990639370781371681)
def q11EdgeS005G036082F01LogP3 : Rat := ((13319817066539230517846871320494606545625357236465580692955280689 : Rat) / 98863915684690207692913007136934661948816316517878115818939724155891823921)
def q11EdgeS005G036082F01LogP4 : Rat := ((31574102444850098821259302723723658429744886263462723621136757223212920613619263970881 : Rat) / 457141248415786463359047396042627048235324350192443275571077828847899522421828838213903643868765761)
def q11EdgeS005G036082F01LogP5 : Rat := ((74845167934195275006876752871587570726567710197699036708559153422063017556633060960428342295388423874541649 : Rat) / 2113795711568255868905685477485517630661520775952083593227479398698844724377668768560425182107378031192317615870281307781201)
def q11EdgeS005G036082F01LogP6 : Rat := ((177417526686069752064540317930237436664434631721336248009703168703469630977267328371250381608962742398207150561390274770776314721 : Rat) / 9774073824509534458169675790524953618211998863642996134291286780992692755015034391897929511963564060061778656096509704766968365742936373416067814241)
theorem q11EdgeS005G036082F01LogH6_exact : hsum (q11EdgeS005G036082F01LogY ^ 2) 6 0 = q11EdgeS005G036082F01LogH6 := by
  have hBridge1 : q11EdgeS005G036082F01LogY = N3.frac (-48687376873) (2150335878679) := by simp only [q11EdgeS005G036082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2150335878679 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2150335878679 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4623944391134187006785041 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-48687376873 : Int) * (-48687376873 : Int) * (4623944391134187006785041 : Int) = (2370460666773535258129 : Int) * 2150335878679 * 2150335878679 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082F01LogY * q11EdgeS005G036082F01LogY) = N3.frac (2370460666773535258129) (4623944391134187006785041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082F01LogY ^ 2) = (q11EdgeS005G036082F01LogY * q11EdgeS005G036082F01LogY) := pow_two q11EdgeS005G036082F01LogY
  have hBridge8 : (q11EdgeS005G036082F01LogY ^ 2) = N3.frac (2370460666773535258129) (4623944391134187006785041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082F01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G036082F01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G036082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G036082F01LogH5_exact : hsum (q11EdgeS005G036082F01LogY ^ 2) 5 1 = q11EdgeS005G036082F01LogH5 := by
  have hBridge1 : q11EdgeS005G036082F01LogY = N3.frac (-48687376873) (2150335878679) := by simp only [q11EdgeS005G036082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2150335878679 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2150335878679 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4623944391134187006785041 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-48687376873 : Int) * (-48687376873 : Int) * (4623944391134187006785041 : Int) = (2370460666773535258129 : Int) * 2150335878679 * 2150335878679 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082F01LogY * q11EdgeS005G036082F01LogY) = N3.frac (2370460666773535258129) (4623944391134187006785041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082F01LogY ^ 2) = (q11EdgeS005G036082F01LogY * q11EdgeS005G036082F01LogY) := pow_two q11EdgeS005G036082F01LogY
  have hBridge8 : (q11EdgeS005G036082F01LogY ^ 2) = N3.frac (2370460666773535258129) (4623944391134187006785041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082F01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G036082F01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G036082F01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G036082F01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4623944391134187006785041 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2370460666773535258129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4623944391134187006785041 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G036082F01LogY ^ 2) * q11EdgeS005G036082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G036082F01LogY ^ 2) * q11EdgeS005G036082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G036082F01LogY ^ 2) * q11EdgeS005G036082F01LogH6)) = q11EdgeS005G036082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G036082F01LogY ^ 2) 5 0 q11EdgeS005G036082F01LogH6 q11EdgeS005G036082F01LogH5 q11EdgeS005G036082F01LogH6_exact hBridge32
theorem q11EdgeS005G036082F01LogH4_exact : hsum (q11EdgeS005G036082F01LogY ^ 2) 4 2 = q11EdgeS005G036082F01LogH4 := by
  have hBridge1 : q11EdgeS005G036082F01LogY = N3.frac (-48687376873) (2150335878679) := by simp only [q11EdgeS005G036082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2150335878679 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2150335878679 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4623944391134187006785041 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-48687376873 : Int) * (-48687376873 : Int) * (4623944391134187006785041 : Int) = (2370460666773535258129 : Int) * 2150335878679 * 2150335878679 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082F01LogY * q11EdgeS005G036082F01LogY) = N3.frac (2370460666773535258129) (4623944391134187006785041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082F01LogY ^ 2) = (q11EdgeS005G036082F01LogY * q11EdgeS005G036082F01LogY) := pow_two q11EdgeS005G036082F01LogY
  have hBridge8 : (q11EdgeS005G036082F01LogY ^ 2) = N3.frac (2370460666773535258129) (4623944391134187006785041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082F01LogH4 = N3.frac (50884722448477018891958612) (457770494722284513671719059) := by simp only [q11EdgeS005G036082F01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G036082F01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G036082F01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4623944391134187006785041 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (50863388302476057074635451 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2370460666773535258129 : Int) * (1 : Int) * (50863388302476057074635451 : Int) = (2370460666773535258129 : Int) * 4623944391134187006785041 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G036082F01LogY ^ 2) * q11EdgeS005G036082F01LogH5) = N3.frac (2370460666773535258129) (50863388302476057074635451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (50863388302476057074635451 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (457770494722284513671719059 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 50863388302476057074635451 + (2370460666773535258129 : Int) * 9) * (457770494722284513671719059 : Int) = (50884722448477018891958612 : Int) * 9 * 50863388302476057074635451 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G036082F01LogY ^ 2) * q11EdgeS005G036082F01LogH5)) = N3.frac (50884722448477018891958612) (457770494722284513671719059) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (457770494722284513671719059 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (457770494722284513671719059 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (50884722448477018891958612 : Int) * 457770494722284513671719059 = (50884722448477018891958612 : Int) * 457770494722284513671719059 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G036082F01LogY ^ 2) * q11EdgeS005G036082F01LogH5)) = q11EdgeS005G036082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G036082F01LogY ^ 2) 4 1 q11EdgeS005G036082F01LogH5 q11EdgeS005G036082F01LogH4 q11EdgeS005G036082F01LogH5_exact hBridge32
theorem q11EdgeS005G036082F01LogH3_exact : hsum (q11EdgeS005G036082F01LogY ^ 2) 3 3 = q11EdgeS005G036082F01LogH3 := by
  have hBridge1 : q11EdgeS005G036082F01LogY = N3.frac (-48687376873) (2150335878679) := by simp only [q11EdgeS005G036082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2150335878679 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2150335878679 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4623944391134187006785041 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-48687376873 : Int) * (-48687376873 : Int) * (4623944391134187006785041 : Int) = (2370460666773535258129 : Int) * 2150335878679 * 2150335878679 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082F01LogY * q11EdgeS005G036082F01LogY) = N3.frac (2370460666773535258129) (4623944391134187006785041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082F01LogY ^ 2) = (q11EdgeS005G036082F01LogY * q11EdgeS005G036082F01LogY) := pow_two q11EdgeS005G036082F01LogY
  have hBridge8 : (q11EdgeS005G036082F01LogY ^ 2) = N3.frac (2370460666773535258129) (4623944391134187006785041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082F01LogH3 = N3.frac (2117549653129556053962415249404001371743177987695055) (14816937180484806025258592478555293513083951490574933) := by simp only [q11EdgeS005G036082F01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G036082F01LogH4 = N3.frac (50884722448477018891958612) (457770494722284513671719059) := by simp only [q11EdgeS005G036082F01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4623944391134187006785041 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (457770494722284513671719059 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2116705311497829432179798925507899073297707355796419 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2370460666773535258129 : Int) * (50884722448477018891958612 : Int) * (2116705311497829432179798925507899073297707355796419 : Int) = (120620233103803111802331985157471206495804556948 : Int) * 4623944391134187006785041 * 457770494722284513671719059 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G036082F01LogY ^ 2) * q11EdgeS005G036082F01LogH4) = N3.frac (120620233103803111802331985157471206495804556948) (2116705311497829432179798925507899073297707355796419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2116705311497829432179798925507899073297707355796419 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (14816937180484806025258592478555293513083951490574933 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2116705311497829432179798925507899073297707355796419 + (120620233103803111802331985157471206495804556948 : Int) * 7) * (14816937180484806025258592478555293513083951490574933 : Int) = (2117549653129556053962415249404001371743177987695055 : Int) * 7 * 2116705311497829432179798925507899073297707355796419 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G036082F01LogY ^ 2) * q11EdgeS005G036082F01LogH4)) = N3.frac (2117549653129556053962415249404001371743177987695055) (14816937180484806025258592478555293513083951490574933) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14816937180484806025258592478555293513083951490574933 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (14816937180484806025258592478555293513083951490574933 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2117549653129556053962415249404001371743177987695055 : Int) * 14816937180484806025258592478555293513083951490574933 = (2117549653129556053962415249404001371743177987695055 : Int) * 14816937180484806025258592478555293513083951490574933 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G036082F01LogY ^ 2) * q11EdgeS005G036082F01LogH4)) = q11EdgeS005G036082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G036082F01LogY ^ 2) 3 2 q11EdgeS005G036082F01LogH4 q11EdgeS005G036082F01LogH3 q11EdgeS005G036082F01LogH4_exact hBridge32
theorem q11EdgeS005G036082F01LogH2_exact : hsum (q11EdgeS005G036082F01LogY ^ 2) 2 4 = q11EdgeS005G036082F01LogH2 := by
  have hBridge1 : q11EdgeS005G036082F01LogY = N3.frac (-48687376873) (2150335878679) := by simp only [q11EdgeS005G036082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2150335878679 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2150335878679 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4623944391134187006785041 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-48687376873 : Int) * (-48687376873 : Int) * (4623944391134187006785041 : Int) = (2370460666773535258129 : Int) * 2150335878679 * 2150335878679 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082F01LogY * q11EdgeS005G036082F01LogY) = N3.frac (2370460666773535258129) (4623944391134187006785041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082F01LogY ^ 2) = (q11EdgeS005G036082F01LogY * q11EdgeS005G036082F01LogY) := pow_two q11EdgeS005G036082F01LogY
  have hBridge8 : (q11EdgeS005G036082F01LogY ^ 2) = N3.frac (2370460666773535258129) (4623944391134187006785041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082F01LogH2 = N3.frac (68537791410303731709916187067625479514169403633830359208283294415808843237728) (342563467847451569655943569729478603652648536734447671312626144200165169886265) := by simp only [q11EdgeS005G036082F01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G036082F01LogH3 = N3.frac (2117549653129556053962415249404001371743177987695055) (14816937180484806025258592478555293513083951490574933) := by simp only [q11EdgeS005G036082F01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4623944391134187006785041 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (14816937180484806025258592478555293513083951490574933 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (68512693569490313931188713945895720730529707346889534262525228840033033977253 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2370460666773535258129 : Int) * (2117549653129556053962415249404001371743177987695055 : Int) * (68512693569490313931188713945895720730529707346889534262525228840033033977253 : Int) = (5019568162683555745494624345951756727939257388164989151613115155161852095 : Int) * 4623944391134187006785041 * 14816937180484806025258592478555293513083951490574933 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G036082F01LogY ^ 2) * q11EdgeS005G036082F01LogH3) = N3.frac (5019568162683555745494624345951756727939257388164989151613115155161852095) (68512693569490313931188713945895720730529707346889534262525228840033033977253) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (68512693569490313931188713945895720730529707346889534262525228840033033977253 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (342563467847451569655943569729478603652648536734447671312626144200165169886265 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 68512693569490313931188713945895720730529707346889534262525228840033033977253 + (5019568162683555745494624345951756727939257388164989151613115155161852095 : Int) * 5) * (342563467847451569655943569729478603652648536734447671312626144200165169886265 : Int) = (68537791410303731709916187067625479514169403633830359208283294415808843237728 : Int) * 5 * 68512693569490313931188713945895720730529707346889534262525228840033033977253 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G036082F01LogY ^ 2) * q11EdgeS005G036082F01LogH3)) = N3.frac (68537791410303731709916187067625479514169403633830359208283294415808843237728) (342563467847451569655943569729478603652648536734447671312626144200165169886265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (342563467847451569655943569729478603652648536734447671312626144200165169886265 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (342563467847451569655943569729478603652648536734447671312626144200165169886265 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (68537791410303731709916187067625479514169403633830359208283294415808843237728 : Int) * 342563467847451569655943569729478603652648536734447671312626144200165169886265 = (68537791410303731709916187067625479514169403633830359208283294415808843237728 : Int) * 342563467847451569655943569729478603652648536734447671312626144200165169886265 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G036082F01LogY ^ 2) * q11EdgeS005G036082F01LogH3)) = q11EdgeS005G036082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G036082F01LogY ^ 2) 2 3 q11EdgeS005G036082F01LogH3 q11EdgeS005G036082F01LogH2 q11EdgeS005G036082F01LogH3_exact hBridge32
theorem q11EdgeS005G036082F01LogH1_exact : hsum (q11EdgeS005G036082F01LogY ^ 2) 1 5 = q11EdgeS005G036082F01LogH1 := by
  have hBridge1 : q11EdgeS005G036082F01LogY = N3.frac (-48687376873) (2150335878679) := by simp only [q11EdgeS005G036082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2150335878679 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2150335878679 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4623944391134187006785041 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-48687376873 : Int) * (-48687376873 : Int) * (4623944391134187006785041 : Int) = (2370460666773535258129 : Int) * 2150335878679 * 2150335878679 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082F01LogY * q11EdgeS005G036082F01LogY) = N3.frac (2370460666773535258129) (4623944391134187006785041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082F01LogY ^ 2) = (q11EdgeS005G036082F01LogY * q11EdgeS005G036082F01LogY) := pow_two q11EdgeS005G036082F01LogY
  have hBridge8 : (q11EdgeS005G036082F01LogY ^ 2) = N3.frac (2370460666773535258129) (4623944391134187006785041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082F01LogH1 = N3.frac (528160608058959019241001276528893266773319662960121746049167707727628696918903193646077773493015944867) (1583994425760700095539099227287702722135398873416815949853784676957971845191636924411176126005273361865) := by simp only [q11EdgeS005G036082F01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G036082F01LogH2 = N3.frac (68537791410303731709916187067625479514169403633830359208283294415808843237728) (342563467847451569655943569729478603652648536734447671312626144200165169886265) := by simp only [q11EdgeS005G036082F01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4623944391134187006785041 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (342563467847451569655943569729478603652648536734447671312626144200165169886265 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1583994425760700095539099227287702722135398873416815949853784676957971845191636924411176126005273361865 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2370460666773535258129 : Int) * (68537791410303731709916187067625479514169403633830359208283294415808843237728 : Int) * (1583994425760700095539099227287702722135398873416815949853784676957971845191636924411176126005273361865 : Int) = (162466138725654061301534099659026061520038487849762764572815408304748521690885509019064824591490912 : Int) * 4623944391134187006785041 * 342563467847451569655943569729478603652648536734447671312626144200165169886265 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G036082F01LogY ^ 2) * q11EdgeS005G036082F01LogH2) = N3.frac (162466138725654061301534099659026061520038487849762764572815408304748521690885509019064824591490912) (1583994425760700095539099227287702722135398873416815949853784676957971845191636924411176126005273361865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1583994425760700095539099227287702722135398873416815949853784676957971845191636924411176126005273361865 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1583994425760700095539099227287702722135398873416815949853784676957971845191636924411176126005273361865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1583994425760700095539099227287702722135398873416815949853784676957971845191636924411176126005273361865 + (162466138725654061301534099659026061520038487849762764572815408304748521690885509019064824591490912 : Int) * 3) * (1583994425760700095539099227287702722135398873416815949853784676957971845191636924411176126005273361865 : Int) = (528160608058959019241001276528893266773319662960121746049167707727628696918903193646077773493015944867 : Int) * 3 * 1583994425760700095539099227287702722135398873416815949853784676957971845191636924411176126005273361865 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G036082F01LogY ^ 2) * q11EdgeS005G036082F01LogH2)) = N3.frac (528160608058959019241001276528893266773319662960121746049167707727628696918903193646077773493015944867) (1583994425760700095539099227287702722135398873416815949853784676957971845191636924411176126005273361865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1583994425760700095539099227287702722135398873416815949853784676957971845191636924411176126005273361865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1583994425760700095539099227287702722135398873416815949853784676957971845191636924411176126005273361865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (528160608058959019241001276528893266773319662960121746049167707727628696918903193646077773493015944867 : Int) * 1583994425760700095539099227287702722135398873416815949853784676957971845191636924411176126005273361865 = (528160608058959019241001276528893266773319662960121746049167707727628696918903193646077773493015944867 : Int) * 1583994425760700095539099227287702722135398873416815949853784676957971845191636924411176126005273361865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G036082F01LogY ^ 2) * q11EdgeS005G036082F01LogH2)) = q11EdgeS005G036082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G036082F01LogY ^ 2) 1 4 q11EdgeS005G036082F01LogH2 q11EdgeS005G036082F01LogH1 q11EdgeS005G036082F01LogH2_exact hBridge32
theorem q11EdgeS005G036082F01LogH0_exact : hsum (q11EdgeS005G036082F01LogY ^ 2) 0 6 = q11EdgeS005G036082F01LogH0 := by
  have hBridge1 : q11EdgeS005G036082F01LogY = N3.frac (-48687376873) (2150335878679) := by simp only [q11EdgeS005G036082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2150335878679 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2150335878679 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4623944391134187006785041 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-48687376873 : Int) * (-48687376873 : Int) * (4623944391134187006785041 : Int) = (2370460666773535258129 : Int) * 2150335878679 * 2150335878679 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082F01LogY * q11EdgeS005G036082F01LogY) = N3.frac (2370460666773535258129) (4623944391134187006785041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082F01LogY ^ 2) = (q11EdgeS005G036082F01LogY * q11EdgeS005G036082F01LogY) := pow_two q11EdgeS005G036082F01LogY
  have hBridge8 : (q11EdgeS005G036082F01LogY ^ 2) = N3.frac (2370460666773535258129) (4623944391134187006785041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082F01LogH0 = N3.frac (7325554124531149541574505366650385741343668083635501186143214998499766107164844080966369296178183511047585916774838139139435308) (7324302140584006585758200179487318590242169488673969650533216116491496969968622283061873256002064878081380538990524731461861465) := by simp only [q11EdgeS005G036082F01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G036082F01LogH1 = N3.frac (528160608058959019241001276528893266773319662960121746049167707727628696918903193646077773493015944867) (1583994425760700095539099227287702722135398873416815949853784676957971845191636924411176126005273361865) := by simp only [q11EdgeS005G036082F01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4623944391134187006785041 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1583994425760700095539099227287702722135398873416815949853784676957971845191636924411176126005273361865 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7324302140584006585758200179487318590242169488673969650533216116491496969968622283061873256002064878081380538990524731461861465 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2370460666773535258129 : Int) * (528160608058959019241001276528893266773319662960121746049167707727628696918903193646077773493015944867 : Int) * (7324302140584006585758200179487318590242169488673969650533216116491496969968622283061873256002064878081380538990524731461861465 : Int) = (1251983947142955816305187163067151101498594961531535609998882008269137196221797904496040176118632966205377784313407677573843 : Int) * 4623944391134187006785041 * 1583994425760700095539099227287702722135398873416815949853784676957971845191636924411176126005273361865 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G036082F01LogY ^ 2) * q11EdgeS005G036082F01LogH1) = N3.frac (1251983947142955816305187163067151101498594961531535609998882008269137196221797904496040176118632966205377784313407677573843) (7324302140584006585758200179487318590242169488673969650533216116491496969968622283061873256002064878081380538990524731461861465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (7324302140584006585758200179487318590242169488673969650533216116491496969968622283061873256002064878081380538990524731461861465 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (7324302140584006585758200179487318590242169488673969650533216116491496969968622283061873256002064878081380538990524731461861465 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 7324302140584006585758200179487318590242169488673969650533216116491496969968622283061873256002064878081380538990524731461861465 + (1251983947142955816305187163067151101498594961531535609998882008269137196221797904496040176118632966205377784313407677573843 : Int) * 1) * (7324302140584006585758200179487318590242169488673969650533216116491496969968622283061873256002064878081380538990524731461861465 : Int) = (7325554124531149541574505366650385741343668083635501186143214998499766107164844080966369296178183511047585916774838139139435308 : Int) * 1 * 7324302140584006585758200179487318590242169488673969650533216116491496969968622283061873256002064878081380538990524731461861465 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G036082F01LogY ^ 2) * q11EdgeS005G036082F01LogH1)) = N3.frac (7325554124531149541574505366650385741343668083635501186143214998499766107164844080966369296178183511047585916774838139139435308) (7324302140584006585758200179487318590242169488673969650533216116491496969968622283061873256002064878081380538990524731461861465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7324302140584006585758200179487318590242169488673969650533216116491496969968622283061873256002064878081380538990524731461861465 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (7324302140584006585758200179487318590242169488673969650533216116491496969968622283061873256002064878081380538990524731461861465 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (7325554124531149541574505366650385741343668083635501186143214998499766107164844080966369296178183511047585916774838139139435308 : Int) * 7324302140584006585758200179487318590242169488673969650533216116491496969968622283061873256002064878081380538990524731461861465 = (7325554124531149541574505366650385741343668083635501186143214998499766107164844080966369296178183511047585916774838139139435308 : Int) * 7324302140584006585758200179487318590242169488673969650533216116491496969968622283061873256002064878081380538990524731461861465 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G036082F01LogY ^ 2) * q11EdgeS005G036082F01LogH1)) = q11EdgeS005G036082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G036082F01LogY ^ 2) 0 5 q11EdgeS005G036082F01LogH1 q11EdgeS005G036082F01LogH0 q11EdgeS005G036082F01LogH1_exact hBridge32
theorem q11EdgeS005G036082F01LogP0_exact : (q11EdgeS005G036082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G036082F01LogP0 := by
  have hBridge1 : q11EdgeS005G036082F01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G036082F01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G036082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G036082F01LogP1_exact : (q11EdgeS005G036082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G036082F01LogP1 := by
  have hBridge1 : q11EdgeS005G036082F01LogP1 = N3.frac (2370460666773535258129) (4623944391134187006785041) := by simp only [q11EdgeS005G036082F01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082F01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G036082F01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082F01LogY = N3.frac (-48687376873) (2150335878679) := by simp only [q11EdgeS005G036082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2150335878679 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2150335878679 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4623944391134187006785041 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-48687376873 : Int) * (-48687376873 : Int) * (4623944391134187006785041 : Int) = (2370460666773535258129 : Int) * 2150335878679 * 2150335878679 := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082F01LogY * q11EdgeS005G036082F01LogY) = N3.frac (2370460666773535258129) (4623944391134187006785041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082F01LogY ^ 2) = (q11EdgeS005G036082F01LogY * q11EdgeS005G036082F01LogY) := pow_two q11EdgeS005G036082F01LogY
  have hBridge10 : (q11EdgeS005G036082F01LogY ^ 2) = N3.frac (2370460666773535258129) (4623944391134187006785041) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4623944391134187006785041 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4623944391134187006785041 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (2370460666773535258129 : Int) * (4623944391134187006785041 : Int) = (2370460666773535258129 : Int) * 1 * 4623944391134187006785041 := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082F01LogP0 * (q11EdgeS005G036082F01LogY ^ 2)) = N3.frac (2370460666773535258129) (4623944391134187006785041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4623944391134187006785041 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4623944391134187006785041 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2370460666773535258129 : Int) * 4623944391134187006785041 = (2370460666773535258129 : Int) * 4623944391134187006785041 := by decide +kernel
  have hBridge19 : (q11EdgeS005G036082F01LogP0 * (q11EdgeS005G036082F01LogY ^ 2)) = q11EdgeS005G036082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082F01LogY ^ 2) 0 q11EdgeS005G036082F01LogP0 q11EdgeS005G036082F01LogP1 q11EdgeS005G036082F01LogP0_exact hBridge19
theorem q11EdgeS005G036082F01LogP2_exact : (q11EdgeS005G036082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G036082F01LogP2 := by
  have hBridge1 : q11EdgeS005G036082F01LogP2 = N3.frac (5619083772720433362916259303396698660580641) (21380861732301307395755544702099990639370781371681) := by simp only [q11EdgeS005G036082F01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082F01LogP1 = N3.frac (2370460666773535258129) (4623944391134187006785041) := by simp only [q11EdgeS005G036082F01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082F01LogY = N3.frac (-48687376873) (2150335878679) := by simp only [q11EdgeS005G036082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2150335878679 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2150335878679 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4623944391134187006785041 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-48687376873 : Int) * (-48687376873 : Int) * (4623944391134187006785041 : Int) = (2370460666773535258129 : Int) * 2150335878679 * 2150335878679 := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082F01LogY * q11EdgeS005G036082F01LogY) = N3.frac (2370460666773535258129) (4623944391134187006785041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082F01LogY ^ 2) = (q11EdgeS005G036082F01LogY * q11EdgeS005G036082F01LogY) := pow_two q11EdgeS005G036082F01LogY
  have hBridge10 : (q11EdgeS005G036082F01LogY ^ 2) = N3.frac (2370460666773535258129) (4623944391134187006785041) := hBridge9.trans hBridge8
  have hInt11 : (4623944391134187006785041 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4623944391134187006785041 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (21380861732301307395755544702099990639370781371681 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2370460666773535258129 : Int) * (2370460666773535258129 : Int) * (21380861732301307395755544702099990639370781371681 : Int) = (5619083772720433362916259303396698660580641 : Int) * 4623944391134187006785041 * 4623944391134187006785041 := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082F01LogP1 * (q11EdgeS005G036082F01LogY ^ 2)) = N3.frac (5619083772720433362916259303396698660580641) (21380861732301307395755544702099990639370781371681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21380861732301307395755544702099990639370781371681 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (21380861732301307395755544702099990639370781371681 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5619083772720433362916259303396698660580641 : Int) * 21380861732301307395755544702099990639370781371681 = (5619083772720433362916259303396698660580641 : Int) * 21380861732301307395755544702099990639370781371681 := by decide +kernel
  have hBridge19 : (q11EdgeS005G036082F01LogP1 * (q11EdgeS005G036082F01LogY ^ 2)) = q11EdgeS005G036082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082F01LogY ^ 2) 1 q11EdgeS005G036082F01LogP1 q11EdgeS005G036082F01LogP2 q11EdgeS005G036082F01LogP1_exact hBridge19
theorem q11EdgeS005G036082F01LogP3_exact : (q11EdgeS005G036082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G036082F01LogP3 := by
  have hBridge1 : q11EdgeS005G036082F01LogP3 = N3.frac (13319817066539230517846871320494606545625357236465580692955280689) (98863915684690207692913007136934661948816316517878115818939724155891823921) := by simp only [q11EdgeS005G036082F01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082F01LogP2 = N3.frac (5619083772720433362916259303396698660580641) (21380861732301307395755544702099990639370781371681) := by simp only [q11EdgeS005G036082F01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082F01LogY = N3.frac (-48687376873) (2150335878679) := by simp only [q11EdgeS005G036082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2150335878679 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2150335878679 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4623944391134187006785041 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-48687376873 : Int) * (-48687376873 : Int) * (4623944391134187006785041 : Int) = (2370460666773535258129 : Int) * 2150335878679 * 2150335878679 := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082F01LogY * q11EdgeS005G036082F01LogY) = N3.frac (2370460666773535258129) (4623944391134187006785041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082F01LogY ^ 2) = (q11EdgeS005G036082F01LogY * q11EdgeS005G036082F01LogY) := pow_two q11EdgeS005G036082F01LogY
  have hBridge10 : (q11EdgeS005G036082F01LogY ^ 2) = N3.frac (2370460666773535258129) (4623944391134187006785041) := hBridge9.trans hBridge8
  have hInt11 : (21380861732301307395755544702099990639370781371681 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4623944391134187006785041 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (98863915684690207692913007136934661948816316517878115818939724155891823921 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5619083772720433362916259303396698660580641 : Int) * (2370460666773535258129 : Int) * (98863915684690207692913007136934661948816316517878115818939724155891823921 : Int) = (13319817066539230517846871320494606545625357236465580692955280689 : Int) * 21380861732301307395755544702099990639370781371681 * 4623944391134187006785041 := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082F01LogP2 * (q11EdgeS005G036082F01LogY ^ 2)) = N3.frac (13319817066539230517846871320494606545625357236465580692955280689) (98863915684690207692913007136934661948816316517878115818939724155891823921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (98863915684690207692913007136934661948816316517878115818939724155891823921 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (98863915684690207692913007136934661948816316517878115818939724155891823921 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (13319817066539230517846871320494606545625357236465580692955280689 : Int) * 98863915684690207692913007136934661948816316517878115818939724155891823921 = (13319817066539230517846871320494606545625357236465580692955280689 : Int) * 98863915684690207692913007136934661948816316517878115818939724155891823921 := by decide +kernel
  have hBridge19 : (q11EdgeS005G036082F01LogP2 * (q11EdgeS005G036082F01LogY ^ 2)) = q11EdgeS005G036082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082F01LogY ^ 2) 2 q11EdgeS005G036082F01LogP2 q11EdgeS005G036082F01LogP3 q11EdgeS005G036082F01LogP2_exact hBridge19
theorem q11EdgeS005G036082F01LogP4_exact : (q11EdgeS005G036082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G036082F01LogP4 := by
  have hBridge1 : q11EdgeS005G036082F01LogP4 = N3.frac (31574102444850098821259302723723658429744886263462723621136757223212920613619263970881) (457141248415786463359047396042627048235324350192443275571077828847899522421828838213903643868765761) := by simp only [q11EdgeS005G036082F01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082F01LogP3 = N3.frac (13319817066539230517846871320494606545625357236465580692955280689) (98863915684690207692913007136934661948816316517878115818939724155891823921) := by simp only [q11EdgeS005G036082F01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082F01LogY = N3.frac (-48687376873) (2150335878679) := by simp only [q11EdgeS005G036082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2150335878679 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2150335878679 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4623944391134187006785041 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-48687376873 : Int) * (-48687376873 : Int) * (4623944391134187006785041 : Int) = (2370460666773535258129 : Int) * 2150335878679 * 2150335878679 := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082F01LogY * q11EdgeS005G036082F01LogY) = N3.frac (2370460666773535258129) (4623944391134187006785041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082F01LogY ^ 2) = (q11EdgeS005G036082F01LogY * q11EdgeS005G036082F01LogY) := pow_two q11EdgeS005G036082F01LogY
  have hBridge10 : (q11EdgeS005G036082F01LogY ^ 2) = N3.frac (2370460666773535258129) (4623944391134187006785041) := hBridge9.trans hBridge8
  have hInt11 : (98863915684690207692913007136934661948816316517878115818939724155891823921 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4623944391134187006785041 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (457141248415786463359047396042627048235324350192443275571077828847899522421828838213903643868765761 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (13319817066539230517846871320494606545625357236465580692955280689 : Int) * (2370460666773535258129 : Int) * (457141248415786463359047396042627048235324350192443275571077828847899522421828838213903643868765761 : Int) = (31574102444850098821259302723723658429744886263462723621136757223212920613619263970881 : Int) * 98863915684690207692913007136934661948816316517878115818939724155891823921 * 4623944391134187006785041 := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082F01LogP3 * (q11EdgeS005G036082F01LogY ^ 2)) = N3.frac (31574102444850098821259302723723658429744886263462723621136757223212920613619263970881) (457141248415786463359047396042627048235324350192443275571077828847899522421828838213903643868765761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (457141248415786463359047396042627048235324350192443275571077828847899522421828838213903643868765761 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (457141248415786463359047396042627048235324350192443275571077828847899522421828838213903643868765761 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (31574102444850098821259302723723658429744886263462723621136757223212920613619263970881 : Int) * 457141248415786463359047396042627048235324350192443275571077828847899522421828838213903643868765761 = (31574102444850098821259302723723658429744886263462723621136757223212920613619263970881 : Int) * 457141248415786463359047396042627048235324350192443275571077828847899522421828838213903643868765761 := by decide +kernel
  have hBridge19 : (q11EdgeS005G036082F01LogP3 * (q11EdgeS005G036082F01LogY ^ 2)) = q11EdgeS005G036082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082F01LogY ^ 2) 3 q11EdgeS005G036082F01LogP3 q11EdgeS005G036082F01LogP4 q11EdgeS005G036082F01LogP3_exact hBridge19
theorem q11EdgeS005G036082F01LogP5_exact : (q11EdgeS005G036082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G036082F01LogP5 := by
  have hBridge1 : q11EdgeS005G036082F01LogP5 = N3.frac (74845167934195275006876752871587570726567710197699036708559153422063017556633060960428342295388423874541649) (2113795711568255868905685477485517630661520775952083593227479398698844724377668768560425182107378031192317615870281307781201) := by simp only [q11EdgeS005G036082F01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082F01LogP4 = N3.frac (31574102444850098821259302723723658429744886263462723621136757223212920613619263970881) (457141248415786463359047396042627048235324350192443275571077828847899522421828838213903643868765761) := by simp only [q11EdgeS005G036082F01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082F01LogY = N3.frac (-48687376873) (2150335878679) := by simp only [q11EdgeS005G036082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2150335878679 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2150335878679 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4623944391134187006785041 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-48687376873 : Int) * (-48687376873 : Int) * (4623944391134187006785041 : Int) = (2370460666773535258129 : Int) * 2150335878679 * 2150335878679 := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082F01LogY * q11EdgeS005G036082F01LogY) = N3.frac (2370460666773535258129) (4623944391134187006785041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082F01LogY ^ 2) = (q11EdgeS005G036082F01LogY * q11EdgeS005G036082F01LogY) := pow_two q11EdgeS005G036082F01LogY
  have hBridge10 : (q11EdgeS005G036082F01LogY ^ 2) = N3.frac (2370460666773535258129) (4623944391134187006785041) := hBridge9.trans hBridge8
  have hInt11 : (457141248415786463359047396042627048235324350192443275571077828847899522421828838213903643868765761 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4623944391134187006785041 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2113795711568255868905685477485517630661520775952083593227479398698844724377668768560425182107378031192317615870281307781201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (31574102444850098821259302723723658429744886263462723621136757223212920613619263970881 : Int) * (2370460666773535258129 : Int) * (2113795711568255868905685477485517630661520775952083593227479398698844724377668768560425182107378031192317615870281307781201 : Int) = (74845167934195275006876752871587570726567710197699036708559153422063017556633060960428342295388423874541649 : Int) * 457141248415786463359047396042627048235324350192443275571077828847899522421828838213903643868765761 * 4623944391134187006785041 := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082F01LogP4 * (q11EdgeS005G036082F01LogY ^ 2)) = N3.frac (74845167934195275006876752871587570726567710197699036708559153422063017556633060960428342295388423874541649) (2113795711568255868905685477485517630661520775952083593227479398698844724377668768560425182107378031192317615870281307781201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2113795711568255868905685477485517630661520775952083593227479398698844724377668768560425182107378031192317615870281307781201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2113795711568255868905685477485517630661520775952083593227479398698844724377668768560425182107378031192317615870281307781201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (74845167934195275006876752871587570726567710197699036708559153422063017556633060960428342295388423874541649 : Int) * 2113795711568255868905685477485517630661520775952083593227479398698844724377668768560425182107378031192317615870281307781201 = (74845167934195275006876752871587570726567710197699036708559153422063017556633060960428342295388423874541649 : Int) * 2113795711568255868905685477485517630661520775952083593227479398698844724377668768560425182107378031192317615870281307781201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G036082F01LogP4 * (q11EdgeS005G036082F01LogY ^ 2)) = q11EdgeS005G036082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082F01LogY ^ 2) 4 q11EdgeS005G036082F01LogP4 q11EdgeS005G036082F01LogP5 q11EdgeS005G036082F01LogP4_exact hBridge19
theorem q11EdgeS005G036082F01LogP6_exact : (q11EdgeS005G036082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G036082F01LogP6 := by
  have hBridge1 : q11EdgeS005G036082F01LogP6 = N3.frac (177417526686069752064540317930237436664434631721336248009703168703469630977267328371250381608962742398207150561390274770776314721) (9774073824509534458169675790524953618211998863642996134291286780992692755015034391897929511963564060061778656096509704766968365742936373416067814241) := by simp only [q11EdgeS005G036082F01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082F01LogP5 = N3.frac (74845167934195275006876752871587570726567710197699036708559153422063017556633060960428342295388423874541649) (2113795711568255868905685477485517630661520775952083593227479398698844724377668768560425182107378031192317615870281307781201) := by simp only [q11EdgeS005G036082F01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082F01LogY = N3.frac (-48687376873) (2150335878679) := by simp only [q11EdgeS005G036082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2150335878679 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2150335878679 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4623944391134187006785041 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-48687376873 : Int) * (-48687376873 : Int) * (4623944391134187006785041 : Int) = (2370460666773535258129 : Int) * 2150335878679 * 2150335878679 := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082F01LogY * q11EdgeS005G036082F01LogY) = N3.frac (2370460666773535258129) (4623944391134187006785041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082F01LogY ^ 2) = (q11EdgeS005G036082F01LogY * q11EdgeS005G036082F01LogY) := pow_two q11EdgeS005G036082F01LogY
  have hBridge10 : (q11EdgeS005G036082F01LogY ^ 2) = N3.frac (2370460666773535258129) (4623944391134187006785041) := hBridge9.trans hBridge8
  have hInt11 : (2113795711568255868905685477485517630661520775952083593227479398698844724377668768560425182107378031192317615870281307781201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4623944391134187006785041 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (9774073824509534458169675790524953618211998863642996134291286780992692755015034391897929511963564060061778656096509704766968365742936373416067814241 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (74845167934195275006876752871587570726567710197699036708559153422063017556633060960428342295388423874541649 : Int) * (2370460666773535258129 : Int) * (9774073824509534458169675790524953618211998863642996134291286780992692755015034391897929511963564060061778656096509704766968365742936373416067814241 : Int) = (177417526686069752064540317930237436664434631721336248009703168703469630977267328371250381608962742398207150561390274770776314721 : Int) * 2113795711568255868905685477485517630661520775952083593227479398698844724377668768560425182107378031192317615870281307781201 * 4623944391134187006785041 := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082F01LogP5 * (q11EdgeS005G036082F01LogY ^ 2)) = N3.frac (177417526686069752064540317930237436664434631721336248009703168703469630977267328371250381608962742398207150561390274770776314721) (9774073824509534458169675790524953618211998863642996134291286780992692755015034391897929511963564060061778656096509704766968365742936373416067814241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9774073824509534458169675790524953618211998863642996134291286780992692755015034391897929511963564060061778656096509704766968365742936373416067814241 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (9774073824509534458169675790524953618211998863642996134291286780992692755015034391897929511963564060061778656096509704766968365742936373416067814241 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (177417526686069752064540317930237436664434631721336248009703168703469630977267328371250381608962742398207150561390274770776314721 : Int) * 9774073824509534458169675790524953618211998863642996134291286780992692755015034391897929511963564060061778656096509704766968365742936373416067814241 = (177417526686069752064540317930237436664434631721336248009703168703469630977267328371250381608962742398207150561390274770776314721 : Int) * 9774073824509534458169675790524953618211998863642996134291286780992692755015034391897929511963564060061778656096509704766968365742936373416067814241 := by decide +kernel
  have hBridge19 : (q11EdgeS005G036082F01LogP5 * (q11EdgeS005G036082F01LogY ^ 2)) = q11EdgeS005G036082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082F01LogY ^ 2) 5 q11EdgeS005G036082F01LogP5 q11EdgeS005G036082F01LogP6 q11EdgeS005G036082F01LogP5_exact hBridge19
def q11EdgeS005G036082F01LogPositive : QI := ⟨((356162564721 : Rat) / 549755813888), ((712325129445 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G036082F01LogPositive_exact : logPos q11EdgeS005G036082F01LogArgument q11EdgeS005G036082F01LogK = q11EdgeS005G036082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G036082F01LogArgument q11EdgeS005G036082F01LogK q11EdgeS005G036082F01LogDown q11EdgeS005G036082F01LogUp q11EdgeS005G036082F01LogY q11EdgeS005G036082F01LogH0 q11EdgeS005G036082F01LogP6 q11EdgeS005G036082F01LogPositive
    q11EdgeS005G036082F01LogDown_exact q11EdgeS005G036082F01LogUp_exact q11EdgeS005G036082F01LogY_exact q11EdgeS005G036082F01LogH0_exact q11EdgeS005G036082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082F01LogDown = N3.frac (1050824250903) (1099511627776) := by simp only [q11EdgeS005G036082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G036082F01LogUp = N3.frac (131353031363) (137438953472) := by simp only [q11EdgeS005G036082F01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G036082F01LogY = N3.frac (-48687376873) (2150335878679) := by simp only [q11EdgeS005G036082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G036082F01LogH0 = N3.frac (7325554124531149541574505366650385741343668083635501186143214998499766107164844080966369296178183511047585916774838139139435308) (7324302140584006585758200179487318590242169488673969650533216116491496969968622283061873256002064878081380538990524731461861465) := by simp only [q11EdgeS005G036082F01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G036082F01LogP6 = N3.frac (177417526686069752064540317930237436664434631721336248009703168703469630977267328371250381608962742398207150561390274770776314721) (9774073824509534458169675790524953618211998863642996134291286780992692755015034391897929511963564060061778656096509704766968365742936373416067814241) := by simp only [q11EdgeS005G036082F01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1050824250903 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G036082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2150335878679 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-48687376873 : Int) * 1 < (0 : Int) * 2150335878679 := by decide +kernel
  have hBridge16 : q11EdgeS005G036082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G036082F01LogY) = N3.frac (48687376873) (2150335878679) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-48687376873) (2150335878679))
  have hInt18 : (2150335878679 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (7324302140584006585758200179487318590242169488673969650533216116491496969968622283061873256002064878081380538990524731461861465 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (15749709679183190387800682150387438732486007082826984667034321838731547159549543472106912286468930890247490428979560618083322389517745204735 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-48687376873 : Int) * (7325554124531149541574505366650385741343668083635501186143214998499766107164844080966369296178183511047585916774838139139435308 : Int) * (15749709679183190387800682150387438732486007082826984667034321838731547159549543472106912286468930890247490428979560618083322389517745204735 : Int) = (-356662014464607652158559124594668376219624665400183330211993233983824242061886869306292947961522979162928174566863757163855698736998831884 : Int) * 2150335878679 * 7324302140584006585758200179487318590242169488673969650533216116491496969968622283061873256002064878081380538990524731461861465 := by decide +kernel
  have hBridge22 : (q11EdgeS005G036082F01LogY * q11EdgeS005G036082F01LogH0) = N3.frac (-356662014464607652158559124594668376219624665400183330211993233983824242061886869306292947961522979162928174566863757163855698736998831884) (15749709679183190387800682150387438732486007082826984667034321838731547159549543472106912286468930890247490428979560618083322389517745204735) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (15749709679183190387800682150387438732486007082826984667034321838731547159549543472106912286468930890247490428979560618083322389517745204735 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (15749709679183190387800682150387438732486007082826984667034321838731547159549543472106912286468930890247490428979560618083322389517745204735 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-356662014464607652158559124594668376219624665400183330211993233983824242061886869306292947961522979162928174566863757163855698736998831884 : Int) * (15749709679183190387800682150387438732486007082826984667034321838731547159549543472106912286468930890247490428979560618083322389517745204735 : Int) = (-713324028929215304317118249189336752439249330800366660423986467967648484123773738612585895923045958325856349133727514327711397473997663768 : Int) * 1 * 15749709679183190387800682150387438732486007082826984667034321838731547159549543472106912286468930890247490428979560618083322389517745204735 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G036082F01LogY * q11EdgeS005G036082F01LogH0)) = N3.frac (-713324028929215304317118249189336752439249330800366660423986467967648484123773738612585895923045958325856349133727514327711397473997663768) (15749709679183190387800682150387438732486007082826984667034321838731547159549543472106912286468930890247490428979560618083322389517745204735) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2150335878679 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (9774073824509534458169675790524953618211998863642996134291286780992692755015034391897929511963564060061778656096509704766968365742936373416067814241 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (21017541625700123825321517961091030081293618873352711599395454443139499411233531262957238695588976165725449537480895956225129795684833729167229840192971684467639 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (48687376873 : Int) * (177417526686069752064540317930237436664434631721336248009703168703469630977267328371250381608962742398207150561390274770776314721 : Int) * (21017541625700123825321517961091030081293618873352711599395454443139499411233531262957238695588976165725449537480895956225129795684833729167229840192971684467639 : Int) = (8637993985640212777931944278572709401254796950089658622004214335528124706100449712080912587640637153757127378905861830601810121603384847433 : Int) * 2150335878679 * 9774073824509534458169675790524953618211998863642996134291286780992692755015034391897929511963564060061778656096509704766968365742936373416067814241 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G036082F01LogY) * q11EdgeS005G036082F01LogP6) = N3.frac (8637993985640212777931944278572709401254796950089658622004214335528124706100449712080912587640637153757127378905861830601810121603384847433) (21017541625700123825321517961091030081293618873352711599395454443139499411233531262957238695588976165725449537480895956225129795684833729167229840192971684467639) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2150335878679 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2150335878679 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4623944391134187006785041 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-48687376873 : Int) * (-48687376873 : Int) * (4623944391134187006785041 : Int) = (2370460666773535258129 : Int) * 2150335878679 * 2150335878679 := by decide +kernel
  have hBridge37 : (q11EdgeS005G036082F01LogY * q11EdgeS005G036082F01LogY) = N3.frac (2370460666773535258129) (4623944391134187006785041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G036082F01LogY ^ 2) = (q11EdgeS005G036082F01LogY * q11EdgeS005G036082F01LogY) := pow_two q11EdgeS005G036082F01LogY
  have hBridge39 : (q11EdgeS005G036082F01LogY ^ 2) = N3.frac (2370460666773535258129) (4623944391134187006785041) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4623944391134187006785041 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4623944391134187006785041 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4623944391134187006785041 - (2370460666773535258129 : Int) * 1) * (4623944391134187006785041 : Int) = (4621573930467413471526912 : Int) * 1 * 4623944391134187006785041 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G036082F01LogY ^ 2)) = N3.frac (4621573930467413471526912) (4623944391134187006785041) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (21017541625700123825321517961091030081293618873352711599395454443139499411233531262957238695588976165725449537480895956225129795684833729167229840192971684467639 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4623944391134187006785041 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (21006767003100526079992567143705758256631095004261071914748041727220838791569617298073866633084258401796617518688043497569775012019689997194173572206166276046848 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4621573930467413471526912 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (8637993985640212777931944278572709401254796950089658622004214335528124706100449712080912587640637153757127378905861830601810121603384847433 : Int) * 4623944391134187006785041 * (21006767003100526079992567143705758256631095004261071914748041727220838791569617298073866633084258401796617518688043497569775012019689997194173572206166276046848 : Int) = (8637993985640212777931944278572709401254796950089658622004214335528124706100449712080912587640637153757127378905861830601810121603384847433 : Int) * 21017541625700123825321517961091030081293618873352711599395454443139499411233531262957238695588976165725449537480895956225129795684833729167229840192971684467639 * (4621573930467413471526912 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G036082F01LogY) * q11EdgeS005G036082F01LogP6) / ((1 : Rat) - (q11EdgeS005G036082F01LogY ^ 2))) = N3.frac (8637993985640212777931944278572709401254796950089658622004214335528124706100449712080912587640637153757127378905861830601810121603384847433) (21006767003100526079992567143705758256631095004261071914748041727220838791569617298073866633084258401796617518688043497569775012019689997194173572206166276046848) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (21006767003100526079992567143705758256631095004261071914748041727220838791569617298073866633084258401796617518688043497569775012019689997194173572206166276046848 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (10503383501550263039996283571852879128315547502130535957374020863610419395784808649036933316542129200898308759344021748784887506009844998597086786103083138023424 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (8637993985640212777931944278572709401254796950089658622004214335528124706100449712080912587640637153757127378905861830601810121603384847433 : Int) * (10503383501550263039996283571852879128315547502130535957374020863610419395784808649036933316542129200898308759344021748784887506009844998597086786103083138023424 : Int) = (8637993985640212777931944278572709401254796950089658622004214335528124706100449712080912587640637153757127378905861830601810121603384847433 : Int) * 1 * 21006767003100526079992567143705758256631095004261071914748041727220838791569617298073866633084258401796617518688043497569775012019689997194173572206166276046848 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G036082F01LogY) * q11EdgeS005G036082F01LogP6) / ((1 : Rat) - (q11EdgeS005G036082F01LogY ^ 2)))) = N3.frac (8637993985640212777931944278572709401254796950089658622004214335528124706100449712080912587640637153757127378905861830601810121603384847433) (10503383501550263039996283571852879128315547502130535957374020863610419395784808649036933316542129200898308759344021748784887506009844998597086786103083138023424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G036082F01LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G036082F01LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G036082F01LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G036082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((131353031363 : Int) * 1099511627776 - (1050824250903 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G036082F01LogUp - q11EdgeS005G036082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1050824250903 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1050824250903 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (1050824250903 : Int) = (1 : Int) * 1099511627776 * (1050824250903 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G036082F01LogUp - q11EdgeS005G036082F01LogDown) / q11EdgeS005G036082F01LogDown) = N3.frac (1) (1050824250903) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (15749709679183190387800682150387438732486007082826984667034321838731547159549543472106912286468930890247490428979560618083322389517745204735 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (10503383501550263039996283571852879128315547502130535957374020863610419395784808649036933316542129200898308759344021748784887506009844998597086786103083138023424 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (1733058277755793401599386789355725056172065337851538432966713442495719200304493427091093997229451318148220945291763588549506438491624424768519319707008717773864960 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-713324028929215304317118249189336752439249330800366660423986467967648484123773738612585895923045958325856349133727514327711397473997663768 : Int) * 10503383501550263039996283571852879128315547502130535957374020863610419395784808649036933316542129200898308759344021748784887506009844998597086786103083138023424 - (8637993985640212777931944278572709401254796950089658622004214335528124706100449712080912587640637153757127378905861830601810121603384847433 : Int) * 15749709679183190387800682150387438732486007082826984667034321838731547159549543472106912286468930890247490428979560618083322389517745204735) * (1733058277755793401599386789355725056172065337851538432966713442495719200304493427091093997229451318148220945291763588549506438491624424768519319707008717773864960 : Int) = (-78492374668458203012719985260226315800346172104994726706010730526388626102572696676612436322549999279862747432856586585846819170009083953480710964671960303143693 : Int) * 15749709679183190387800682150387438732486007082826984667034321838731547159549543472106912286468930890247490428979560618083322389517745204735 * 10503383501550263039996283571852879128315547502130535957374020863610419395784808649036933316542129200898308759344021748784887506009844998597086786103083138023424 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G036082F01LogY * q11EdgeS005G036082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G036082F01LogY) * q11EdgeS005G036082F01LogP6) / ((1 : Rat) - (q11EdgeS005G036082F01LogY ^ 2))))) = N3.frac (-78492374668458203012719985260226315800346172104994726706010730526388626102572696676612436322549999279862747432856586585846819170009083953480710964671960303143693) (1733058277755793401599386789355725056172065337851538432966713442495719200304493427091093997229451318148220945291763588549506438491624424768519319707008717773864960) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G036082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1733058277755793401599386789355725056172065337851538432966713442495719200304493427091093997229451318148220945291763588549506438491624424768519319707008717773864960 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (165277316833094921264589957175800805680471929345277636810942978143283767729234068593129539225525981726476759461571081976843494271433298565723354311657783296000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-78492374668458203012719985260226315800346172104994726706010730526388626102572696676612436322549999279862747432856586585846819170009083953480710964671960303143693 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 1733058277755793401599386789355725056172065337851538432966713442495719200304493427091093997229451318148220945291763588549506438491624424768519319707008717773864960) * (165277316833094921264589957175800805680471929345277636810942978143283767729234068593129539225525981726476759461571081976843494271433298565723354311657783296000000000000000000000 : Int) = (107075889997868020586410839284309778421775453592414210125132184587919709346788481517082437860482917152932727994795580551471772288729810773636524730274462483550074003430942770307 : Int) * 1733058277755793401599386789355725056172065337851538432966713442495719200304493427091093997229451318148220945291763588549506438491624424768519319707008717773864960 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G036082F01LogY * q11EdgeS005G036082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G036082F01LogY) * q11EdgeS005G036082F01LogP6) / ((1 : Rat) - (q11EdgeS005G036082F01LogY ^ 2))))) + ((q11EdgeS005G036082F01LogK : Rat) * L2.lo)) = N3.frac (107075889997868020586410839284309778421775453592414210125132184587919709346788481517082437860482917152932727994795580551471772288729810773636524730274462483550074003430942770307) (165277316833094921264589957175800805680471929345277636810942978143283767729234068593129539225525981726476759461571081976843494271433298565723354311657783296000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (15749709679183190387800682150387438732486007082826984667034321838731547159549543472106912286468930890247490428979560618083322389517745204735 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (10503383501550263039996283571852879128315547502130535957374020863610419395784808649036933316542129200898308759344021748784887506009844998597086786103083138023424 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (247579753965113343085626684193675008024580762550219776138101920356531314329213346727299142461350188306888706470251941221358062641660632109788474243858388253409280 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-713324028929215304317118249189336752439249330800366660423986467967648484123773738612585895923045958325856349133727514327711397473997663768 : Int) * 10503383501550263039996283571852879128315547502130535957374020863610419395784808649036933316542129200898308759344021748784887506009844998597086786103083138023424 + (8637993985640212777931944278572709401254796950089658622004214335528124706100449712080912587640637153757127378905861830601810121603384847433 : Int) * 15749709679183190387800682150387438732486007082826984667034321838731547159549543472106912286468930890247490428979560618083322389517745204735) * (247579753965113343085626684193675008024580762550219776138101920356531314329213346727299142461350188306888706470251941221358062641660632109788474243858388253409280 : Int) = (-11213196381208314715695635320709292226232661499009390371942378218979862679615900849412593595648121553553720896990739475015281019281449935626016232077549043355829 : Int) * 15749709679183190387800682150387438732486007082826984667034321838731547159549543472106912286468930890247490428979560618083322389517745204735 * 10503383501550263039996283571852879128315547502130535957374020863610419395784808649036933316542129200898308759344021748784887506009844998597086786103083138023424 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G036082F01LogY * q11EdgeS005G036082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G036082F01LogY) * q11EdgeS005G036082F01LogP6) / ((1 : Rat) - (q11EdgeS005G036082F01LogY ^ 2))))) = N3.frac (-11213196381208314715695635320709292226232661499009390371942378218979862679615900849412593595648121553553720896990739475015281019281449935626016232077549043355829) (247579753965113343085626684193675008024580762550219776138101920356531314329213346727299142461350188306888706470251941221358062641660632109788474243858388253409280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (247579753965113343085626684193675008024580762550219776138101920356531314329213346727299142461350188306888706470251941221358062641660632109788474243858388253409280 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1050824250903 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (1733058277755793401599386789355725056172065337851538432966713442495719200304493427091093997229451318148220945291763588549506438491624424768519319707008717773864960 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-11213196381208314715695635320709292226232661499009390371942378218979862679615900849412593595648121553553720896990739475015281019281449935626016232077549043355829 : Int) * 1050824250903 + (1 : Int) * 247579753965113343085626684193675008024580762550219776138101920356531314329213346727299142461350188306888706470251941221358062641660632109788474243858388253409280) * (1733058277755793401599386789355725056172065337851538432966713442495719200304493427091093997229451318148220945291763588549506438491624424768519319707008717773864960 : Int) = (-78492374666808965969263910825404317514693803751178193569426955802665829179086164157271085862305046495790645495850750896053034066606143981601462010286138709898483 : Int) * 247579753965113343085626684193675008024580762550219776138101920356531314329213346727299142461350188306888706470251941221358062641660632109788474243858388253409280 * 1050824250903 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G036082F01LogY * q11EdgeS005G036082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G036082F01LogY) * q11EdgeS005G036082F01LogP6) / ((1 : Rat) - (q11EdgeS005G036082F01LogY ^ 2))))) + ((q11EdgeS005G036082F01LogUp - q11EdgeS005G036082F01LogDown) / q11EdgeS005G036082F01LogDown)) = N3.frac (-78492374666808965969263910825404317514693803751178193569426955802665829179086164157271085862305046495790645495850750896053034066606143981601462010286138709898483) (1733058277755793401599386789355725056172065337851538432966713442495719200304493427091093997229451318148220945291763588549506438491624424768519319707008717773864960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G036082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1733058277755793401599386789355725056172065337851538432966713442495719200304493427091093997229451318148220945291763588549506438491624424768519319707008717773864960 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (165277316833094921264589957175800805680471929345277636810942978143283767729234068593129539225525981726476759461571081976843494271433298565723354311657783296000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-78492374666808965969263910825404317514693803751178193569426955802665829179086164157271085862305046495790645495850750896053034066606143981601462010286138709898483 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 1733058277755793401599386789355725056172065337851538432966713442495719200304493427091093997229451318148220945291763588549506438491624424768519319707008717773864960) * (165277316833094921264589957175800805680471929345277636810942978143283767729234068593129539225525981726476759461571081976843494271433298565723354311657783296000000000000000000000 : Int) = (107075889998025304087577100262300671946636956730305241218038739769573145564711955443801823928879432637853534491819667218336358742043133180446212859020251631691336946670823209853 : Int) * 1733058277755793401599386789355725056172065337851538432966713442495719200304493427091093997229451318148220945291763588549506438491624424768519319707008717773864960 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G036082F01LogY * q11EdgeS005G036082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G036082F01LogY) * q11EdgeS005G036082F01LogP6) / ((1 : Rat) - (q11EdgeS005G036082F01LogY ^ 2))))) + ((q11EdgeS005G036082F01LogUp - q11EdgeS005G036082F01LogDown) / q11EdgeS005G036082F01LogDown)) + ((q11EdgeS005G036082F01LogK : Rat) * L2.hi)) = N3.frac (107075889998025304087577100262300671946636956730305241218038739769573145564711955443801823928879432637853534491819667218336358742043133180446212859020251631691336946670823209853) (165277316833094921264589957175800805680471929345277636810942978143283767729234068593129539225525981726476759461571081976843494271433298565723354311657783296000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (165277316833094921264589957175800805680471929345277636810942978143283767729234068593129539225525981726476759461571081976843494271433298565723354311657783296000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (712325129442 : Int) * 165277316833094921264589957175800805680471929345277636810942978143283767729234068593129539225525981726476759461571081976843494271433298565723354311657783296000000000000000000000 ≤ (107075889997868020586410839284309778421775453592414210125132184587919709346788481517082437860482917152932727994795580551471772288729810773636524730274462483550074003430942770307 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (107075889997868020586410839284309778421775453592414210125132184587919709346788481517082437860482917152932727994795580551471772288729810773636524730274462483550074003430942770307 : Int) * 1099511627776 < ((712325129442 : Int)+1) * 165277316833094921264589957175800805680471929345277636810942978143283767729234068593129539225525981726476759461571081976843494271433298565723354311657783296000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G036082F01LogY * q11EdgeS005G036082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G036082F01LogY) * q11EdgeS005G036082F01LogP6) / ((1 : Rat) - (q11EdgeS005G036082F01LogY ^ 2))))) + ((q11EdgeS005G036082F01LogK : Rat) * L2.lo))) = N3.frac (712325129442) 1099511627776 := root129_rdn_cert (712325129442 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (165277316833094921264589957175800805680471929345277636810942978143283767729234068593129539225525981726476759461571081976843494271433298565723354311657783296000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((712325129445 : Int)-1) * 165277316833094921264589957175800805680471929345277636810942978143283767729234068593129539225525981726476759461571081976843494271433298565723354311657783296000000000000000000000 < (107075889998025304087577100262300671946636956730305241218038739769573145564711955443801823928879432637853534491819667218336358742043133180446212859020251631691336946670823209853 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (107075889998025304087577100262300671946636956730305241218038739769573145564711955443801823928879432637853534491819667218336358742043133180446212859020251631691336946670823209853 : Int) * 1099511627776 ≤ (712325129445 : Int) * 165277316833094921264589957175800805680471929345277636810942978143283767729234068593129539225525981726476759461571081976843494271433298565723354311657783296000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G036082F01LogY * q11EdgeS005G036082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G036082F01LogY) * q11EdgeS005G036082F01LogP6) / ((1 : Rat) - (q11EdgeS005G036082F01LogY ^ 2))))) + ((q11EdgeS005G036082F01LogUp - q11EdgeS005G036082F01LogDown) / q11EdgeS005G036082F01LogDown)) + ((q11EdgeS005G036082F01LogK : Rat) * L2.hi))) = N3.frac (712325129445) 1099511627776 := root129_rup_cert (712325129445 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G036082F01LogPositive.lo = N3.frac (356162564721) (549755813888) := by simp only [q11EdgeS005G036082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G036082F01LogPositive.hi = N3.frac (712325129445) (1099511627776) := by simp only [q11EdgeS005G036082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (712325129442 : Int) * 549755813888 = (356162564721 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G036082F01LogY * q11EdgeS005G036082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G036082F01LogY) * q11EdgeS005G036082F01LogP6) / ((1 : Rat) - (q11EdgeS005G036082F01LogY ^ 2))))) + ((q11EdgeS005G036082F01LogK : Rat) * L2.lo))) = q11EdgeS005G036082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (712325129445 : Int) * 1099511627776 = (712325129445 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G036082F01LogY * q11EdgeS005G036082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G036082F01LogY) * q11EdgeS005G036082F01LogP6) / ((1 : Rat) - (q11EdgeS005G036082F01LogY ^ 2))))) + ((q11EdgeS005G036082F01LogUp - q11EdgeS005G036082F01LogDown) / q11EdgeS005G036082F01LogDown)) + ((q11EdgeS005G036082F01LogK : Rat) * L2.hi))) = q11EdgeS005G036082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G036082F01LogValue : QI := ⟨((356162564721 : Rat) / 549755813888), ((712325129445 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G036082F01LogValue_exact : logI q11EdgeS005G036082F01LogArgument = q11EdgeS005G036082F01LogValue := by
  refine q11LogI082_exact q11EdgeS005G036082F01LogArgument q11EdgeS005G036082F01LogK q11EdgeS005G036082F01LogPositive q11EdgeS005G036082F01LogValue q11EdgeS005G036082F01LogK_exact q11EdgeS005G036082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082F01LogArgument = N3.frac (881871952987548633458174469714341544834779886041) (461365668752683275891641698903748484426025000000) := by simp only [q11EdgeS005G036082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (461365668752683275891641698903748484426025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 461365668752683275891641698903748484426025000000 < (881871952987548633458174469714341544834779886041 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G036082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G036082F01LogPositive.lo = N3.frac (356162564721) (549755813888) := by simp only [q11EdgeS005G036082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G036082F01LogPositive.hi = N3.frac (712325129445) (1099511627776) := by simp only [q11EdgeS005G036082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G036082F01LogValue.lo = N3.frac (356162564721) (549755813888) := by simp only [q11EdgeS005G036082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G036082F01LogValue.hi = N3.frac (712325129445) (1099511627776) := by simp only [q11EdgeS005G036082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (356162564721 : Int) * 549755813888 = (356162564721 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G036082F01LogPositive.lo = q11EdgeS005G036082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (712325129445 : Int) * 1099511627776 = (712325129445 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G036082F01LogPositive.hi = q11EdgeS005G036082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G036082F01AtanMagnitude : Rat := ((929619851514633202819429 : Rat) / 132961966958450000000000)
def q11EdgeS005G036082F01AtanReduced : Rat := ((132961966958450000000000 : Rat) / 929619851514633202819429)
def q11EdgeS005G036082F01AtanRatio : Rat := ((-397771983680833202819429 : Rat) / 3851441373016982811277716)
def q11EdgeS005G036082F01AtanDown : Rat := ((-56778083697 : Rat) / 549755813888)
def q11EdgeS005G036082F01AtanUp : Rat := ((-113556167393 : Rat) / 1099511627776)
def q11EdgeS005G036082F01AtanIndex : Nat := 1
theorem q11EdgeS005G036082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G036082F01AtanArgument = q11EdgeS005G036082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS005G036082F01AtanArgument = N3.frac (929619851514633202819429) (132961966958450000000000) := by simp only [q11EdgeS005G036082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (132961966958450000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 132961966958450000000000 ≤ (929619851514633202819429 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G036082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G036082F01AtanMagnitude = N3.frac (929619851514633202819429) (132961966958450000000000) := by simp only [q11EdgeS005G036082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (132961966958450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (132961966958450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (929619851514633202819429 : Int) * 132961966958450000000000 = (929619851514633202819429 : Int) * 132961966958450000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G036082F01AtanArgument = q11EdgeS005G036082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G036082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS005G036082F01AtanMagnitude = q11EdgeS005G036082F01AtanReduced := by
  have hBridge1 : q11EdgeS005G036082F01AtanMagnitude = N3.frac (929619851514633202819429) (132961966958450000000000) := by simp only [q11EdgeS005G036082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (132961966958450000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 132961966958450000000000 < (929619851514633202819429 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G036082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (132961966958450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (929619851514633202819429 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (929619851514633202819429 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 132961966958450000000000 * (929619851514633202819429 : Int) = (132961966958450000000000 : Int) * 1 * (929619851514633202819429 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G036082F01AtanMagnitude) = N3.frac (132961966958450000000000) (929619851514633202819429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G036082F01AtanReduced = N3.frac (132961966958450000000000) (929619851514633202819429) := by simp only [q11EdgeS005G036082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (929619851514633202819429 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (929619851514633202819429 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (132961966958450000000000 : Int) * 929619851514633202819429 = (132961966958450000000000 : Int) * 929619851514633202819429 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G036082F01AtanMagnitude) = q11EdgeS005G036082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G036082F01AtanIndex_exact : atIdx q11EdgeS005G036082F01AtanReduced = q11EdgeS005G036082F01AtanIndex := by
  have hBridge1 : q11EdgeS005G036082F01AtanReduced = N3.frac (132961966958450000000000) (929619851514633202819429) := by simp only [q11EdgeS005G036082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (929619851514633202819429 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 929619851514633202819429 ≤ (132961966958450000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G036082F01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (929619851514633202819429 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (132961966958450000000000 : Int) * 8 < (3 : Int) * 929619851514633202819429 := by decide +kernel
  have hBridge25 : q11EdgeS005G036082F01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G036082F01AtanIndex]
theorem q11EdgeS005G036082F01AtanRatio_exact : (q11EdgeS005G036082F01AtanReduced - (q11EdgeS005G036082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS005G036082F01AtanReduced * ((q11EdgeS005G036082F01AtanIndex : Rat) / 4)) = q11EdgeS005G036082F01AtanRatio := by
  have hBridge1 : q11EdgeS005G036082F01AtanReduced = N3.frac (132961966958450000000000) (929619851514633202819429) := by simp only [q11EdgeS005G036082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G036082F01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G036082F01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G036082F01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G036082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (929619851514633202819429 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3718479406058532811277716 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((132961966958450000000000 : Int) * 4 - (1 : Int) * 929619851514633202819429) * (3718479406058532811277716 : Int) = (-397771983680833202819429 : Int) * 929619851514633202819429 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G036082F01AtanReduced - ((q11EdgeS005G036082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-397771983680833202819429) (3718479406058532811277716) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (929619851514633202819429 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (929619851514633202819429 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (132961966958450000000000 : Int) * (1 : Int) * (929619851514633202819429 : Int) = (33240491739612500000000 : Int) * 929619851514633202819429 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G036082F01AtanReduced * ((q11EdgeS005G036082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (33240491739612500000000) (929619851514633202819429) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (929619851514633202819429 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (929619851514633202819429 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 929619851514633202819429 + (33240491739612500000000 : Int) * 1) * (929619851514633202819429 : Int) = (962860343254245702819429 : Int) * 1 * 929619851514633202819429 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G036082F01AtanReduced * ((q11EdgeS005G036082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (962860343254245702819429) (929619851514633202819429) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3718479406058532811277716 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (929619851514633202819429 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3851441373016982811277716 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (962860343254245702819429 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-397771983680833202819429 : Int) * 929619851514633202819429 * (3851441373016982811277716 : Int) = (-397771983680833202819429 : Int) * 3718479406058532811277716 * (962860343254245702819429 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G036082F01AtanReduced - ((q11EdgeS005G036082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G036082F01AtanReduced * ((q11EdgeS005G036082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-397771983680833202819429) (3851441373016982811277716) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G036082F01AtanRatio = N3.frac (-397771983680833202819429) (3851441373016982811277716) := by simp only [q11EdgeS005G036082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (3851441373016982811277716 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (3851441373016982811277716 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-397771983680833202819429 : Int) * 3851441373016982811277716 = (-397771983680833202819429 : Int) * 3851441373016982811277716 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G036082F01AtanReduced - ((q11EdgeS005G036082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G036082F01AtanReduced * ((q11EdgeS005G036082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G036082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G036082F01AtanDown_exact : rdn q11EdgeS005G036082F01AtanRatio = q11EdgeS005G036082F01AtanDown := by
  have hBridge1 : q11EdgeS005G036082F01AtanRatio = N3.frac (-397771983680833202819429) (3851441373016982811277716) := by simp only [q11EdgeS005G036082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (3851441373016982811277716 : Nat) := by decide +kernel
  have hInt3 : (-113556167394 : Int) * 3851441373016982811277716 ≤ (-397771983680833202819429 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-397771983680833202819429 : Int) * 1099511627776 < ((-113556167394 : Int)+1) * 3851441373016982811277716 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G036082F01AtanRatio) = N3.frac (-113556167394) 1099511627776 := root129_rdn_cert (-113556167394 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G036082F01AtanDown = N3.frac (-56778083697) (549755813888) := by simp only [q11EdgeS005G036082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-113556167394 : Int) * 549755813888 = (-56778083697 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G036082F01AtanRatio) = q11EdgeS005G036082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G036082F01AtanUp_exact : rup q11EdgeS005G036082F01AtanRatio = q11EdgeS005G036082F01AtanUp := by
  have hBridge1 : q11EdgeS005G036082F01AtanRatio = N3.frac (-397771983680833202819429) (3851441373016982811277716) := by simp only [q11EdgeS005G036082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (3851441373016982811277716 : Nat) := by decide +kernel
  have hInt3 : ((-113556167393 : Int)-1) * 3851441373016982811277716 < (-397771983680833202819429 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-397771983680833202819429 : Int) * 1099511627776 ≤ (-113556167393 : Int) * 3851441373016982811277716 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G036082F01AtanRatio) = N3.frac (-113556167393) 1099511627776 := root129_rup_cert (-113556167393 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G036082F01AtanUp = N3.frac (-113556167393) (1099511627776) := by simp only [q11EdgeS005G036082F01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-113556167393 : Int) * 1099511627776 = (-113556167393 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G036082F01AtanRatio) = q11EdgeS005G036082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G036082F01AtanH0 : Rat := ((967435446676926292036943560555037202116315306830539121062712861691011810323961335479631945868939040102908981216345295293 : Rat) / (385 * 2 ^ 390))
def q11EdgeS005G036082F01AtanH1 : Rat := ((3191921051724969914481807500424374320580486578803466298843566731795410899674480044463010658767849 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS005G036082F01AtanH2 : Rat := ((2109675225670718467512569024848856925531692066456376914137646367491415293 : Rat) / (385 * 2 ^ 234))
def q11EdgeS005G036082F01AtanH3 : Rat := ((996519284248269609830956597675706109550264943175 : Rat) / (77 * 2 ^ 156))
def q11EdgeS005G036082F01AtanH4 : Rat := ((3295532246845498395751703 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G036082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G036082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G036082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G036082F01AtanP1 : Rat := ((3223750788303537187809 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G036082F01AtanP2 : Rat := ((10392569145087677440865270311366996138220481 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G036082F01AtanP3 : Rat := ((33503052973975417691489735485241893203748188355820235864347316129 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G036082F01AtanP4 : Rat := ((108005493435428418758305628013631056647174667050828744305739635328347928395053367871361 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G036082F01AtanP5 : Rat := ((348182794603574875834995102412793707596597192532295375270513111022021203907036786500299304452615270409438049 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G036082F01AtanP6 : Rat := ((1122454558577003079907515398168505180241639138211696683516069828442920213808106637330438154605583572453604544376423529405463544641 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G036082F01AtanH6_exact : hsum (-q11EdgeS005G036082F01AtanDown ^ 2) 6 0 = q11EdgeS005G036082F01AtanH6 := by
  have hBridge1 : q11EdgeS005G036082F01AtanDown = N3.frac (-56778083697) (549755813888) := by simp only [q11EdgeS005G036082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-56778083697 : Int) * (-56778083697 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3223750788303537187809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G036082F01AtanDown * q11EdgeS005G036082F01AtanDown) = N3.frac (3223750788303537187809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082F01AtanDown ^ 2) = (q11EdgeS005G036082F01AtanDown * q11EdgeS005G036082F01AtanDown) := pow_two q11EdgeS005G036082F01AtanDown
  have hBridge8 : (q11EdgeS005G036082F01AtanDown ^ 2) = N3.frac (3223750788303537187809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082F01AtanDown ^ 2)) = N3.frac (-3223750788303537187809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3223750788303537187809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082F01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G036082F01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G036082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G036082F01AtanH5_exact : hsum (-q11EdgeS005G036082F01AtanDown ^ 2) 5 1 = q11EdgeS005G036082F01AtanH5 := by
  have hBridge1 : q11EdgeS005G036082F01AtanDown = N3.frac (-56778083697) (549755813888) := by simp only [q11EdgeS005G036082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-56778083697 : Int) * (-56778083697 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3223750788303537187809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G036082F01AtanDown * q11EdgeS005G036082F01AtanDown) = N3.frac (3223750788303537187809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082F01AtanDown ^ 2) = (q11EdgeS005G036082F01AtanDown * q11EdgeS005G036082F01AtanDown) := pow_two q11EdgeS005G036082F01AtanDown
  have hBridge8 : (q11EdgeS005G036082F01AtanDown ^ 2) = N3.frac (3223750788303537187809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082F01AtanDown ^ 2)) = N3.frac (-3223750788303537187809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3223750788303537187809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082F01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G036082F01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G036082F01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G036082F01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-3223750788303537187809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G036082F01AtanDown ^ 2)) * q11EdgeS005G036082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G036082F01AtanDown ^ 2)) * q11EdgeS005G036082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G036082F01AtanDown ^ 2)) * q11EdgeS005G036082F01AtanH6)) = q11EdgeS005G036082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G036082F01AtanDown ^ 2) 5 0 q11EdgeS005G036082F01AtanH6 q11EdgeS005G036082F01AtanH5 q11EdgeS005G036082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7c7ef8e6ad7a68b9 : q11EdgeS005G036082F01AtanH4 = N3.frac (3295532246845498395751703) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G036082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082F01AtanH4_exact : hsum (-q11EdgeS005G036082F01AtanDown ^ 2) 4 2 = q11EdgeS005G036082F01AtanH4 := by
  have hBridge1 : q11EdgeS005G036082F01AtanDown = N3.frac (-56778083697) (549755813888) := by simp only [q11EdgeS005G036082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-56778083697 : Int) * (-56778083697 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3223750788303537187809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G036082F01AtanDown * q11EdgeS005G036082F01AtanDown) = N3.frac (3223750788303537187809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082F01AtanDown ^ 2) = (q11EdgeS005G036082F01AtanDown * q11EdgeS005G036082F01AtanDown) := pow_two q11EdgeS005G036082F01AtanDown
  have hBridge8 : (q11EdgeS005G036082F01AtanDown ^ 2) = N3.frac (3223750788303537187809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082F01AtanDown ^ 2)) = N3.frac (-3223750788303537187809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3223750788303537187809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082F01AtanH4 = N3.frac (3295532246845498395751703) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7c7ef8e6ad7a68b9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G036082F01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G036082F01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3223750788303537187809 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-3223750788303537187809 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G036082F01AtanDown ^ 2)) * q11EdgeS005G036082F01AtanH5) = N3.frac (-3223750788303537187809) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-3223750788303537187809 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3295532246845498395751703 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G036082F01AtanDown ^ 2)) * q11EdgeS005G036082F01AtanH5)) = N3.frac (3295532246845498395751703) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3295532246845498395751703 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3295532246845498395751703 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G036082F01AtanDown ^ 2)) * q11EdgeS005G036082F01AtanH5)) = q11EdgeS005G036082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G036082F01AtanDown ^ 2) 4 1 q11EdgeS005G036082F01AtanH5 q11EdgeS005G036082F01AtanH4 q11EdgeS005G036082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_736ad3135fd5067a : q11EdgeS005G036082F01AtanH3 = N3.frac (996519284248269609830956597675706109550264943175) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G036082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082F01AtanH3_exact : hsum (-q11EdgeS005G036082F01AtanDown ^ 2) 3 3 = q11EdgeS005G036082F01AtanH3 := by
  have hBridge1 : q11EdgeS005G036082F01AtanDown = N3.frac (-56778083697) (549755813888) := by simp only [q11EdgeS005G036082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-56778083697 : Int) * (-56778083697 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3223750788303537187809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G036082F01AtanDown * q11EdgeS005G036082F01AtanDown) = N3.frac (3223750788303537187809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082F01AtanDown ^ 2) = (q11EdgeS005G036082F01AtanDown * q11EdgeS005G036082F01AtanDown) := pow_two q11EdgeS005G036082F01AtanDown
  have hBridge8 : (q11EdgeS005G036082F01AtanDown ^ 2) = N3.frac (3223750788303537187809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082F01AtanDown ^ 2)) = N3.frac (-3223750788303537187809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3223750788303537187809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082F01AtanH3 = N3.frac (996519284248269609830956597675706109550264943175) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_736ad3135fd5067a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G036082F01AtanH4 = N3.frac (3295532246845498395751703) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7c7ef8e6ad7a68b9
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3223750788303537187809 : Int) * (3295532246845498395751703 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-1180441630960878062010960688105495209026954303 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G036082F01AtanDown ^ 2)) * q11EdgeS005G036082F01AtanH4) = N3.frac (-1180441630960878062010960688105495209026954303) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-1180441630960878062010960688105495209026954303 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (996519284248269609830956597675706109550264943175 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G036082F01AtanDown ^ 2)) * q11EdgeS005G036082F01AtanH4)) = N3.frac (996519284248269609830956597675706109550264943175) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (996519284248269609830956597675706109550264943175 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (996519284248269609830956597675706109550264943175 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G036082F01AtanDown ^ 2)) * q11EdgeS005G036082F01AtanH4)) = q11EdgeS005G036082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G036082F01AtanDown ^ 2) 3 2 q11EdgeS005G036082F01AtanH4 q11EdgeS005G036082F01AtanH3 q11EdgeS005G036082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e0495bc5476a6e99 : q11EdgeS005G036082F01AtanH2 = N3.frac (2109675225670718467512569024848856925531692066456376914137646367491415293) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G036082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082F01AtanH2_exact : hsum (-q11EdgeS005G036082F01AtanDown ^ 2) 2 4 = q11EdgeS005G036082F01AtanH2 := by
  have hBridge1 : q11EdgeS005G036082F01AtanDown = N3.frac (-56778083697) (549755813888) := by simp only [q11EdgeS005G036082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-56778083697 : Int) * (-56778083697 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3223750788303537187809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G036082F01AtanDown * q11EdgeS005G036082F01AtanDown) = N3.frac (3223750788303537187809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082F01AtanDown ^ 2) = (q11EdgeS005G036082F01AtanDown * q11EdgeS005G036082F01AtanDown) := pow_two q11EdgeS005G036082F01AtanDown
  have hBridge8 : (q11EdgeS005G036082F01AtanDown ^ 2) = N3.frac (3223750788303537187809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082F01AtanDown ^ 2)) = N3.frac (-3223750788303537187809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3223750788303537187809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082F01AtanH2 = N3.frac (2109675225670718467512569024848856925531692066456376914137646367491415293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e0495bc5476a6e99
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G036082F01AtanH3 = N3.frac (996519284248269609830956597675706109550264943175) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_736ad3135fd5067a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-3223750788303537187809 : Int) * (996519284248269609830956597675706109550264943175 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-3212529828155035803467156146493382764649899394420428970482218687753575 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G036082F01AtanDown ^ 2)) * q11EdgeS005G036082F01AtanH3) = N3.frac (-3212529828155035803467156146493382764649899394420428970482218687753575) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-3212529828155035803467156146493382764649899394420428970482218687753575 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2109675225670718467512569024848856925531692066456376914137646367491415293 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G036082F01AtanDown ^ 2)) * q11EdgeS005G036082F01AtanH3)) = N3.frac (2109675225670718467512569024848856925531692066456376914137646367491415293) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2109675225670718467512569024848856925531692066456376914137646367491415293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2109675225670718467512569024848856925531692066456376914137646367491415293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G036082F01AtanDown ^ 2)) * q11EdgeS005G036082F01AtanH3)) = q11EdgeS005G036082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G036082F01AtanDown ^ 2) 2 3 q11EdgeS005G036082F01AtanH3 q11EdgeS005G036082F01AtanH2 q11EdgeS005G036082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4b652a42d45e366c : q11EdgeS005G036082F01AtanH1 = N3.frac (3191921051724969914481807500424374320580486578803466298843566731795410899674480044463010658767849) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G036082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082F01AtanH1_exact : hsum (-q11EdgeS005G036082F01AtanDown ^ 2) 1 5 = q11EdgeS005G036082F01AtanH1 := by
  have hBridge1 : q11EdgeS005G036082F01AtanDown = N3.frac (-56778083697) (549755813888) := by simp only [q11EdgeS005G036082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-56778083697 : Int) * (-56778083697 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3223750788303537187809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G036082F01AtanDown * q11EdgeS005G036082F01AtanDown) = N3.frac (3223750788303537187809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082F01AtanDown ^ 2) = (q11EdgeS005G036082F01AtanDown * q11EdgeS005G036082F01AtanDown) := pow_two q11EdgeS005G036082F01AtanDown
  have hBridge8 : (q11EdgeS005G036082F01AtanDown ^ 2) = N3.frac (3223750788303537187809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082F01AtanDown ^ 2)) = N3.frac (-3223750788303537187809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3223750788303537187809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082F01AtanH1 = N3.frac (3191921051724969914481807500424374320580486578803466298843566731795410899674480044463010658767849) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4b652a42d45e366c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G036082F01AtanH2 = N3.frac (2109675225670718467512569024848856925531692066456376914137646367491415293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e0495bc5476a6e99
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3223750788303537187809 : Int) * (2109675225670718467512569024848856925531692066456376914137646367491415293 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-6801067171820421373360204123226221423745673090656176986533770406158078266770469239986555763037 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G036082F01AtanDown ^ 2)) * q11EdgeS005G036082F01AtanH2) = N3.frac (-6801067171820421373360204123226221423745673090656176986533770406158078266770469239986555763037) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-6801067171820421373360204123226221423745673090656176986533770406158078266770469239986555763037 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3191921051724969914481807500424374320580486578803466298843566731795410899674480044463010658767849 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G036082F01AtanDown ^ 2)) * q11EdgeS005G036082F01AtanH2)) = N3.frac (3191921051724969914481807500424374320580486578803466298843566731795410899674480044463010658767849) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3191921051724969914481807500424374320580486578803466298843566731795410899674480044463010658767849 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3191921051724969914481807500424374320580486578803466298843566731795410899674480044463010658767849 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G036082F01AtanDown ^ 2)) * q11EdgeS005G036082F01AtanH2)) = q11EdgeS005G036082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G036082F01AtanDown ^ 2) 1 4 q11EdgeS005G036082F01AtanH2 q11EdgeS005G036082F01AtanH1 q11EdgeS005G036082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_98c3d45a077fc702 : q11EdgeS005G036082F01AtanH0 = N3.frac (967435446676926292036943560555037202116315306830539121062712861691011810323961335479631945868939040102908981216345295293) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G036082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082F01AtanH0_exact : hsum (-q11EdgeS005G036082F01AtanDown ^ 2) 0 6 = q11EdgeS005G036082F01AtanH0 := by
  have hBridge1 : q11EdgeS005G036082F01AtanDown = N3.frac (-56778083697) (549755813888) := by simp only [q11EdgeS005G036082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-56778083697 : Int) * (-56778083697 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3223750788303537187809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G036082F01AtanDown * q11EdgeS005G036082F01AtanDown) = N3.frac (3223750788303537187809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082F01AtanDown ^ 2) = (q11EdgeS005G036082F01AtanDown * q11EdgeS005G036082F01AtanDown) := pow_two q11EdgeS005G036082F01AtanDown
  have hBridge8 : (q11EdgeS005G036082F01AtanDown ^ 2) = N3.frac (3223750788303537187809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082F01AtanDown ^ 2)) = N3.frac (-3223750788303537187809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3223750788303537187809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082F01AtanH0 = N3.frac (967435446676926292036943560555037202116315306830539121062712861691011810323961335479631945868939040102908981216345295293) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_98c3d45a077fc702
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G036082F01AtanH1 = N3.frac (3191921051724969914481807500424374320580486578803466298843566731795410899674480044463010658767849) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4b652a42d45e366c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3223750788303537187809 : Int) * (3191921051724969914481807500424374320580486578803466298843566731795410899674480044463010658767849 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-3429986002233675753611987512501442040849468793729484835533087789602774125729933985615574651425281286566332464814650947 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G036082F01AtanDown ^ 2)) * q11EdgeS005G036082F01AtanH1) = N3.frac (-3429986002233675753611987512501442040849468793729484835533087789602774125729933985615574651425281286566332464814650947) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-3429986002233675753611987512501442040849468793729484835533087789602774125729933985615574651425281286566332464814650947 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (967435446676926292036943560555037202116315306830539121062712861691011810323961335479631945868939040102908981216345295293 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G036082F01AtanDown ^ 2)) * q11EdgeS005G036082F01AtanH1)) = N3.frac (967435446676926292036943560555037202116315306830539121062712861691011810323961335479631945868939040102908981216345295293) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (967435446676926292036943560555037202116315306830539121062712861691011810323961335479631945868939040102908981216345295293 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (967435446676926292036943560555037202116315306830539121062712861691011810323961335479631945868939040102908981216345295293 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G036082F01AtanDown ^ 2)) * q11EdgeS005G036082F01AtanH1)) = q11EdgeS005G036082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G036082F01AtanDown ^ 2) 0 5 q11EdgeS005G036082F01AtanH1 q11EdgeS005G036082F01AtanH0 q11EdgeS005G036082F01AtanH1_exact hBridge33
theorem q11EdgeS005G036082F01AtanP0_exact : (q11EdgeS005G036082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G036082F01AtanP0 := by
  have hBridge1 : q11EdgeS005G036082F01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G036082F01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G036082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ec0bc845ab21087f : q11EdgeS005G036082F01AtanP1 = N3.frac (3223750788303537187809) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G036082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082F01AtanP1_exact : (q11EdgeS005G036082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G036082F01AtanP1 := by
  have hBridge1 : q11EdgeS005G036082F01AtanP1 = N3.frac (3223750788303537187809) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ec0bc845ab21087f
  have hBridge2 : q11EdgeS005G036082F01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G036082F01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082F01AtanDown = N3.frac (-56778083697) (549755813888) := by simp only [q11EdgeS005G036082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-56778083697 : Int) * (-56778083697 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3223750788303537187809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G036082F01AtanDown * q11EdgeS005G036082F01AtanDown) = N3.frac (3223750788303537187809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082F01AtanDown ^ 2) = (q11EdgeS005G036082F01AtanDown * q11EdgeS005G036082F01AtanDown) := pow_two q11EdgeS005G036082F01AtanDown
  have hBridge10 : (q11EdgeS005G036082F01AtanDown ^ 2) = N3.frac (3223750788303537187809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3223750788303537187809 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3223750788303537187809 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G036082F01AtanP0 * (q11EdgeS005G036082F01AtanDown ^ 2)) = N3.frac (3223750788303537187809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3223750788303537187809 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (3223750788303537187809 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082F01AtanP0 * (q11EdgeS005G036082F01AtanDown ^ 2)) = q11EdgeS005G036082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082F01AtanDown ^ 2) 0 q11EdgeS005G036082F01AtanP0 q11EdgeS005G036082F01AtanP1 q11EdgeS005G036082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d5ea118a76761aad : q11EdgeS005G036082F01AtanP2 = N3.frac (10392569145087677440865270311366996138220481) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G036082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082F01AtanP2_exact : (q11EdgeS005G036082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G036082F01AtanP2 := by
  have hBridge1 : q11EdgeS005G036082F01AtanP2 = N3.frac (10392569145087677440865270311366996138220481) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d5ea118a76761aad
  have hBridge2 : q11EdgeS005G036082F01AtanP1 = N3.frac (3223750788303537187809) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ec0bc845ab21087f
  have hBridge3 : q11EdgeS005G036082F01AtanDown = N3.frac (-56778083697) (549755813888) := by simp only [q11EdgeS005G036082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-56778083697 : Int) * (-56778083697 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3223750788303537187809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G036082F01AtanDown * q11EdgeS005G036082F01AtanDown) = N3.frac (3223750788303537187809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082F01AtanDown ^ 2) = (q11EdgeS005G036082F01AtanDown * q11EdgeS005G036082F01AtanDown) := pow_two q11EdgeS005G036082F01AtanDown
  have hBridge10 : (q11EdgeS005G036082F01AtanDown ^ 2) = N3.frac (3223750788303537187809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3223750788303537187809 : Int) * (3223750788303537187809 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (10392569145087677440865270311366996138220481 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G036082F01AtanP1 * (q11EdgeS005G036082F01AtanDown ^ 2)) = N3.frac (10392569145087677440865270311366996138220481) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10392569145087677440865270311366996138220481 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (10392569145087677440865270311366996138220481 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082F01AtanP1 * (q11EdgeS005G036082F01AtanDown ^ 2)) = q11EdgeS005G036082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082F01AtanDown ^ 2) 1 q11EdgeS005G036082F01AtanP1 q11EdgeS005G036082F01AtanP2 q11EdgeS005G036082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e1b145aa332a4f9e : q11EdgeS005G036082F01AtanP3 = N3.frac (33503052973975417691489735485241893203748188355820235864347316129) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G036082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082F01AtanP3_exact : (q11EdgeS005G036082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G036082F01AtanP3 := by
  have hBridge1 : q11EdgeS005G036082F01AtanP3 = N3.frac (33503052973975417691489735485241893203748188355820235864347316129) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e1b145aa332a4f9e
  have hBridge2 : q11EdgeS005G036082F01AtanP2 = N3.frac (10392569145087677440865270311366996138220481) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d5ea118a76761aad
  have hBridge3 : q11EdgeS005G036082F01AtanDown = N3.frac (-56778083697) (549755813888) := by simp only [q11EdgeS005G036082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-56778083697 : Int) * (-56778083697 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3223750788303537187809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G036082F01AtanDown * q11EdgeS005G036082F01AtanDown) = N3.frac (3223750788303537187809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082F01AtanDown ^ 2) = (q11EdgeS005G036082F01AtanDown * q11EdgeS005G036082F01AtanDown) := pow_two q11EdgeS005G036082F01AtanDown
  have hBridge10 : (q11EdgeS005G036082F01AtanDown ^ 2) = N3.frac (3223750788303537187809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10392569145087677440865270311366996138220481 : Int) * (3223750788303537187809 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (33503052973975417691489735485241893203748188355820235864347316129 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G036082F01AtanP2 * (q11EdgeS005G036082F01AtanDown ^ 2)) = N3.frac (33503052973975417691489735485241893203748188355820235864347316129) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33503052973975417691489735485241893203748188355820235864347316129 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (33503052973975417691489735485241893203748188355820235864347316129 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082F01AtanP2 * (q11EdgeS005G036082F01AtanDown ^ 2)) = q11EdgeS005G036082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082F01AtanDown ^ 2) 2 q11EdgeS005G036082F01AtanP2 q11EdgeS005G036082F01AtanP3 q11EdgeS005G036082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_71e46b9833849519 : q11EdgeS005G036082F01AtanP4 = N3.frac (108005493435428418758305628013631056647174667050828744305739635328347928395053367871361) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G036082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082F01AtanP4_exact : (q11EdgeS005G036082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G036082F01AtanP4 := by
  have hBridge1 : q11EdgeS005G036082F01AtanP4 = N3.frac (108005493435428418758305628013631056647174667050828744305739635328347928395053367871361) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_71e46b9833849519
  have hBridge2 : q11EdgeS005G036082F01AtanP3 = N3.frac (33503052973975417691489735485241893203748188355820235864347316129) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e1b145aa332a4f9e
  have hBridge3 : q11EdgeS005G036082F01AtanDown = N3.frac (-56778083697) (549755813888) := by simp only [q11EdgeS005G036082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-56778083697 : Int) * (-56778083697 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3223750788303537187809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G036082F01AtanDown * q11EdgeS005G036082F01AtanDown) = N3.frac (3223750788303537187809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082F01AtanDown ^ 2) = (q11EdgeS005G036082F01AtanDown * q11EdgeS005G036082F01AtanDown) := pow_two q11EdgeS005G036082F01AtanDown
  have hBridge10 : (q11EdgeS005G036082F01AtanDown ^ 2) = N3.frac (3223750788303537187809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (33503052973975417691489735485241893203748188355820235864347316129 : Int) * (3223750788303537187809 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (108005493435428418758305628013631056647174667050828744305739635328347928395053367871361 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G036082F01AtanP3 * (q11EdgeS005G036082F01AtanDown ^ 2)) = N3.frac (108005493435428418758305628013631056647174667050828744305739635328347928395053367871361) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (108005493435428418758305628013631056647174667050828744305739635328347928395053367871361 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (108005493435428418758305628013631056647174667050828744305739635328347928395053367871361 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082F01AtanP3 * (q11EdgeS005G036082F01AtanDown ^ 2)) = q11EdgeS005G036082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082F01AtanDown ^ 2) 3 q11EdgeS005G036082F01AtanP3 q11EdgeS005G036082F01AtanP4 q11EdgeS005G036082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0304794818fba612 : q11EdgeS005G036082F01AtanP5 = N3.frac (348182794603574875834995102412793707596597192532295375270513111022021203907036786500299304452615270409438049) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G036082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082F01AtanP5_exact : (q11EdgeS005G036082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G036082F01AtanP5 := by
  have hBridge1 : q11EdgeS005G036082F01AtanP5 = N3.frac (348182794603574875834995102412793707596597192532295375270513111022021203907036786500299304452615270409438049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0304794818fba612
  have hBridge2 : q11EdgeS005G036082F01AtanP4 = N3.frac (108005493435428418758305628013631056647174667050828744305739635328347928395053367871361) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_71e46b9833849519
  have hBridge3 : q11EdgeS005G036082F01AtanDown = N3.frac (-56778083697) (549755813888) := by simp only [q11EdgeS005G036082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-56778083697 : Int) * (-56778083697 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3223750788303537187809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G036082F01AtanDown * q11EdgeS005G036082F01AtanDown) = N3.frac (3223750788303537187809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082F01AtanDown ^ 2) = (q11EdgeS005G036082F01AtanDown * q11EdgeS005G036082F01AtanDown) := pow_two q11EdgeS005G036082F01AtanDown
  have hBridge10 : (q11EdgeS005G036082F01AtanDown ^ 2) = N3.frac (3223750788303537187809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (108005493435428418758305628013631056647174667050828744305739635328347928395053367871361 : Int) * (3223750788303537187809 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (348182794603574875834995102412793707596597192532295375270513111022021203907036786500299304452615270409438049 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G036082F01AtanP4 * (q11EdgeS005G036082F01AtanDown ^ 2)) = N3.frac (348182794603574875834995102412793707596597192532295375270513111022021203907036786500299304452615270409438049) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (348182794603574875834995102412793707596597192532295375270513111022021203907036786500299304452615270409438049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (348182794603574875834995102412793707596597192532295375270513111022021203907036786500299304452615270409438049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082F01AtanP4 * (q11EdgeS005G036082F01AtanDown ^ 2)) = q11EdgeS005G036082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082F01AtanDown ^ 2) 4 q11EdgeS005G036082F01AtanP4 q11EdgeS005G036082F01AtanP5 q11EdgeS005G036082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5052b24a931f7ea4 : q11EdgeS005G036082F01AtanP6 = N3.frac (1122454558577003079907515398168505180241639138211696683516069828442920213808106637330438154605583572453604544376423529405463544641) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G036082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082F01AtanP6_exact : (q11EdgeS005G036082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G036082F01AtanP6 := by
  have hBridge1 : q11EdgeS005G036082F01AtanP6 = N3.frac (1122454558577003079907515398168505180241639138211696683516069828442920213808106637330438154605583572453604544376423529405463544641) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5052b24a931f7ea4
  have hBridge2 : q11EdgeS005G036082F01AtanP5 = N3.frac (348182794603574875834995102412793707596597192532295375270513111022021203907036786500299304452615270409438049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0304794818fba612
  have hBridge3 : q11EdgeS005G036082F01AtanDown = N3.frac (-56778083697) (549755813888) := by simp only [q11EdgeS005G036082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-56778083697 : Int) * (-56778083697 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3223750788303537187809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G036082F01AtanDown * q11EdgeS005G036082F01AtanDown) = N3.frac (3223750788303537187809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082F01AtanDown ^ 2) = (q11EdgeS005G036082F01AtanDown * q11EdgeS005G036082F01AtanDown) := pow_two q11EdgeS005G036082F01AtanDown
  have hBridge10 : (q11EdgeS005G036082F01AtanDown ^ 2) = N3.frac (3223750788303537187809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (348182794603574875834995102412793707596597192532295375270513111022021203907036786500299304452615270409438049 : Int) * (3223750788303537187809 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1122454558577003079907515398168505180241639138211696683516069828442920213808106637330438154605583572453604544376423529405463544641 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G036082F01AtanP5 * (q11EdgeS005G036082F01AtanDown ^ 2)) = N3.frac (1122454558577003079907515398168505180241639138211696683516069828442920213808106637330438154605583572453604544376423529405463544641) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1122454558577003079907515398168505180241639138211696683516069828442920213808106637330438154605583572453604544376423529405463544641 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1122454558577003079907515398168505180241639138211696683516069828442920213808106637330438154605583572453604544376423529405463544641 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082F01AtanP5 * (q11EdgeS005G036082F01AtanDown ^ 2)) = q11EdgeS005G036082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082F01AtanDown ^ 2) 5 q11EdgeS005G036082F01AtanP5 q11EdgeS005G036082F01AtanP6 q11EdgeS005G036082F01AtanP5_exact hBridge19
def q11EdgeS005G036082F01AtanSeries : QI := ⟨((-215817044391733854750918851448384441954176570041003709222172346322505320165853623932236260201318818159148332507394729253662132924801790122705192818720491057 : Rat) / (5005 * 2 ^ 507)), ((-215817044389777512550863775757526040851835363199783647453594755011300255584063640794332091206753868072412594959152590096416106008024123358330017974052338127 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS005G036082F01AtanShifted : QI := ⟨((28411781860800799003910687598540839287815297069367393309833808663654185498448625987243433207631875181932881771823650301699606408886026242040774004943764073682617475930783 : Rat) / (477313995361328125 * 2 ^ 507)), ((28411781860987370335340093345853725502791770547300449951443928524490130879161052621270760106704744625866041967378142645194051733537422700872357479211272100417100124382561 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS005G036082F01AtanPositive : QI := ⟨((285734444517871366236558895204837985338807524346524508787268396869832475921304193317973569696082355953109066892184751973000246436218058193863750539161868960556816430144159 : Rat) / (477313995361328125 * 2 ^ 507)), ((285734444518057937568988259447788090185340151049104912459935907687726864861059825109308095670533972720479163538672542064696607523446263622141203908998966610840609947772257 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS005G036082F01AtanValue : QI := ⟨((392726730127 : Rat) / 274877906944), ((785453460255 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_449f87782b909b9d : q11EdgeS005G036082F01AtanSeries.lo = N3.frac (-215817044391733854750918851448384441954176570041003709222172346322505320165853623932236260201318818159148332507394729253662132924801790122705192818720491057) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G036082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bc3388092c5432eb : q11EdgeS005G036082F01AtanSeries.hi = N3.frac (-215817044389777512550863775757526040851835363199783647453594755011300255584063640794332091206753868072412594959152590096416106008024123358330017974052338127) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G036082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082F01AtanSeries_exact : atser q11EdgeS005G036082F01AtanRatio = q11EdgeS005G036082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G036082F01AtanRatio q11EdgeS005G036082F01AtanDown q11EdgeS005G036082F01AtanUp q11EdgeS005G036082F01AtanH0 q11EdgeS005G036082F01AtanP6 q11EdgeS005G036082F01AtanSeries
    q11EdgeS005G036082F01AtanDown_exact q11EdgeS005G036082F01AtanUp_exact q11EdgeS005G036082F01AtanH0_exact q11EdgeS005G036082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082F01AtanDown = N3.frac (-56778083697) (549755813888) := by simp only [q11EdgeS005G036082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G036082F01AtanUp = N3.frac (-113556167393) (1099511627776) := by simp only [q11EdgeS005G036082F01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G036082F01AtanH0 = N3.frac (967435446676926292036943560555037202116315306830539121062712861691011810323961335479631945868939040102908981216345295293) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_98c3d45a077fc702
  have hBridge7 : q11EdgeS005G036082F01AtanP6 = N3.frac (1122454558577003079907515398168505180241639138211696683516069828442920213808106637330438154605583572453604544376423529405463544641) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5052b24a931f7ea4
  have hInt8 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-56778083697 : Int) * 1 < (0 : Int) * 549755813888 := by decide +kernel
  have hBridge11 : q11EdgeS005G036082F01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-56778083697 : Int) * (967435446676926292036943560555037202116315306830539121062712861691011810323961335479631945868939040102908981216345295293 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (-54929130762867101527973446097259090036708856020466586011331526446970653519189365390454438261301594211553805628674654040598134138221 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G036082F01AtanDown * q11EdgeS005G036082F01AtanH0) = N3.frac (-54929130762867101527973446097259090036708856020466586011331526446970653519189365390454438261301594211553805628674654040598134138221) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G036082F01AtanDown) = N3.frac (56778083697) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-56778083697) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (56778083697 : Int) * (1122454558577003079907515398168505180241639138211696683516069828442920213808106637330438154605583572453604544376423529405463544641 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (63730818872964270090415688296527667633137857673854665201052732963828555086689813751448842187878050100299022469944125826103549786708993817777 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G036082F01AtanDown) * q11EdgeS005G036082F01AtanP6) = N3.frac (63730818872964270090415688296527667633137857673854665201052732963828555086689813751448842187878050100299022469944125826103549786708993817777) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (63730818872964270090415688296527667633137857673854665201052732963828555086689813751448842187878050100299022469944125826103549786708993817777 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (63730818872964270090415688296527667633137857673854665201052732963828555086689813751448842187878050100299022469944125826103549786708993817777 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G036082F01AtanDown) * q11EdgeS005G036082F01AtanP6) / (13 : Rat)) = N3.frac (63730818872964270090415688296527667633137857673854665201052732963828555086689813751448842187878050100299022469944125826103549786708993817777) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-54929130762867101527973446097259090036708856020466586011331526446970653519189365390454438261301594211553805628674654040598134138221 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (63730818872964270090415688296527667633137857673854665201052732963828555086689813751448842187878050100299022469944125826103549786708993817777 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-215817044391733854750918851448384441954176570041003709222172346322505320165853623932236260201318818159148332507394729253662132924801790122705192818720491057 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G036082F01AtanDown * q11EdgeS005G036082F01AtanH0) - (((-q11EdgeS005G036082F01AtanDown) * q11EdgeS005G036082F01AtanP6) / (13 : Rat))) = N3.frac (-215817044391733854750918851448384441954176570041003709222172346322505320165853623932236260201318818159148332507394729253662132924801790122705192818720491057) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-54929130762867101527973446097259090036708856020466586011331526446970653519189365390454438261301594211553805628674654040598134138221 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (63730818872964270090415688296527667633137857673854665201052732963828555086689813751448842187878050100299022469944125826103549786708993817777 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-215817044391684782020386668960414821874188243736926193071763478230300509561471475944819509044730202550663666408817499006360275947915690389369426893480802767 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G036082F01AtanDown * q11EdgeS005G036082F01AtanH0) + (((-q11EdgeS005G036082F01AtanDown) * q11EdgeS005G036082F01AtanP6) / (13 : Rat))) = N3.frac (-215817044391684782020386668960414821874188243736926193071763478230300509561471475944819509044730202550663666408817499006360275947915690389369426893480802767) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-113556167393 : Int) * 549755813888 - (-56778083697 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge44 : (q11EdgeS005G036082F01AtanUp - q11EdgeS005G036082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-215817044391684782020386668960414821874188243736926193071763478230300509561471475944819509044730202550663666408817499006360275947915690389369426893480802767 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-215817044389777512550863775757526040851835363199783647453594755011300255584063640794332091206753868072412594959152590096416106008024123358330017974052338127 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G036082F01AtanDown * q11EdgeS005G036082F01AtanH0) + (((-q11EdgeS005G036082F01AtanDown) * q11EdgeS005G036082F01AtanP6) / (13 : Rat))) + (q11EdgeS005G036082F01AtanUp - q11EdgeS005G036082F01AtanDown)) = N3.frac (-215817044389777512550863775757526040851835363199783647453594755011300255584063640794332091206753868072412594959152590096416106008024123358330017974052338127) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G036082F01AtanSeries.lo = N3.frac (-215817044391733854750918851448384441954176570041003709222172346322505320165853623932236260201318818159148332507394729253662132924801790122705192818720491057) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_449f87782b909b9d
  have hBridge53 : q11EdgeS005G036082F01AtanSeries.hi = N3.frac (-215817044389777512550863775757526040851835363199783647453594755011300255584063640794332091206753868072412594959152590096416106008024123358330017974052338127) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bc3388092c5432eb
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-215817044391733854750918851448384441954176570041003709222172346322505320165853623932236260201318818159148332507394729253662132924801790122705192818720491057 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (-215817044391733854750918851448384441954176570041003709222172346322505320165853623932236260201318818159148332507394729253662132924801790122705192818720491057 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G036082F01AtanDown * q11EdgeS005G036082F01AtanH0) - (((-q11EdgeS005G036082F01AtanDown) * q11EdgeS005G036082F01AtanP6) / (13 : Rat))) = q11EdgeS005G036082F01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-215817044389777512550863775757526040851835363199783647453594755011300255584063640794332091206753868072412594959152590096416106008024123358330017974052338127 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (-215817044389777512550863775757526040851835363199783647453594755011300255584063640794332091206753868072412594959152590096416106008024123358330017974052338127 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G036082F01AtanDown * q11EdgeS005G036082F01AtanH0) + (((-q11EdgeS005G036082F01AtanDown) * q11EdgeS005G036082F01AtanP6) / (13 : Rat))) + (q11EdgeS005G036082F01AtanUp - q11EdgeS005G036082F01AtanDown)) = q11EdgeS005G036082F01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_3b5ac32c1fd5ad84 : q11EdgeS005G036082F01AtanShifted.lo = N3.frac (28411781860800799003910687598540839287815297069367393309833808663654185498448625987243433207631875181932881771823650301699606408886026242040774004943764073682617475930783) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G036082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8cffb07b1f9f24fa : q11EdgeS005G036082F01AtanShifted.hi = N3.frac (28411781860987370335340093345853725502791770547300449951443928524490130879161052621270760106704744625866041967378142645194051733537422700872357479211272100417100124382561) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G036082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082F01AtanShifted_exact : atanS q11EdgeS005G036082F01AtanReduced = q11EdgeS005G036082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G036082F01AtanReduced q11EdgeS005G036082F01AtanRatio q11EdgeS005G036082F01AtanIndex q11EdgeS005G036082F01AtanSeries q11EdgeS005G036082F01AtanShifted
    q11EdgeS005G036082F01AtanIndex_exact q11EdgeS005G036082F01AtanRatio_exact q11EdgeS005G036082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G036082F01AtanSeries.lo = N3.frac (-215817044391733854750918851448384441954176570041003709222172346322505320165853623932236260201318818159148332507394729253662132924801790122705192818720491057) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_449f87782b909b9d
  have hBridge9 : q11EdgeS005G036082F01AtanSeries.hi = N3.frac (-215817044389777512550863775757526040851835363199783647453594755011300255584063640794332091206753868072412594959152590096416106008024123358330017974052338127) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bc3388092c5432eb
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (-215817044391733854750918851448384441954176570041003709222172346322505320165853623932236260201318818159148332507394729253662132924801790122705192818720491057 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (28411781860800799003910687598540839287815297069367393309833808663654185498448625987243433207631875181932881771823650301699606408886026242040774004943764073682617475930783 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G036082F01AtanSeries.lo) = N3.frac (28411781860800799003910687598540839287815297069367393309833808663654185498448625987243433207631875181932881771823650301699606408886026242040774004943764073682617475930783) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (-215817044389777512550863775757526040851835363199783647453594755011300255584063640794332091206753868072412594959152590096416106008024123358330017974052338127 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (28411781860987370335340093345853725502791770547300449951443928524490130879161052621270760106704744625866041967378142645194051733537422700872357479211272100417100124382561 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G036082F01AtanSeries.hi) = N3.frac (28411781860987370335340093345853725502791770547300449951443928524490130879161052621270760106704744625866041967378142645194051733537422700872357479211272100417100124382561) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G036082F01AtanShifted.lo = N3.frac (28411781860800799003910687598540839287815297069367393309833808663654185498448625987243433207631875181932881771823650301699606408886026242040774004943764073682617475930783) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3b5ac32c1fd5ad84
  have hBridge21 : q11EdgeS005G036082F01AtanShifted.hi = N3.frac (28411781860987370335340093345853725502791770547300449951443928524490130879161052621270760106704744625866041967378142645194051733537422700872357479211272100417100124382561) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8cffb07b1f9f24fa
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (28411781860800799003910687598540839287815297069367393309833808663654185498448625987243433207631875181932881771823650301699606408886026242040774004943764073682617475930783 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (28411781860800799003910687598540839287815297069367393309833808663654185498448625987243433207631875181932881771823650301699606408886026242040774004943764073682617475930783 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G036082F01AtanSeries.lo) = q11EdgeS005G036082F01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (28411781860987370335340093345853725502791770547300449951443928524490130879161052621270760106704744625866041967378142645194051733537422700872357479211272100417100124382561 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (28411781860987370335340093345853725502791770547300449951443928524490130879161052621270760106704744625866041967378142645194051733537422700872357479211272100417100124382561 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G036082F01AtanSeries.hi) = q11EdgeS005G036082F01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G036082F01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_4ddbcfbcc5db309e : q11EdgeS005G036082F01AtanPositive.lo = N3.frac (285734444517871366236558895204837985338807524346524508787268396869832475921304193317973569696082355953109066892184751973000246436218058193863750539161868960556816430144159) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G036082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5ffb59a562eb2f1e : q11EdgeS005G036082F01AtanPositive.hi = N3.frac (285734444518057937568988259447788090185340151049104912459935907687726864861059825109308095670533972720479163538672542064696607523446263622141203908998966610840609947772257) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G036082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082F01AtanPositive_exact : atanP q11EdgeS005G036082F01AtanMagnitude = q11EdgeS005G036082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G036082F01AtanMagnitude q11EdgeS005G036082F01AtanReduced q11EdgeS005G036082F01AtanShifted q11EdgeS005G036082F01AtanPositive
    q11EdgeS005G036082F01AtanReduced_exact q11EdgeS005G036082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082F01AtanMagnitude = N3.frac (929619851514633202819429) (132961966958450000000000) := by simp only [q11EdgeS005G036082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (132961966958450000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 132961966958450000000000 < (929619851514633202819429 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G036082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G036082F01AtanShifted.lo = N3.frac (28411781860800799003910687598540839287815297069367393309833808663654185498448625987243433207631875181932881771823650301699606408886026242040774004943764073682617475930783) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3b5ac32c1fd5ad84
  have hBridge24 : q11EdgeS005G036082F01AtanShifted.hi = N3.frac (28411781860987370335340093345853725502791770547300449951443928524490130879161052621270760106704744625866041967378142645194051733537422700872357479211272100417100124382561) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8cffb07b1f9f24fa
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (28411781860987370335340093345853725502791770547300449951443928524490130879161052621270760106704744625866041967378142645194051733537422700872357479211272100417100124382561 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (285734444517871366236558895204837985338807524346524508787268396869832475921304193317973569696082355953109066892184751973000246436218058193863750539161868960556816430144159 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G036082F01AtanShifted.hi) = N3.frac (285734444517871366236558895204837985338807524346524508787268396869832475921304193317973569696082355953109066892184751973000246436218058193863750539161868960556816430144159) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (28411781860800799003910687598540839287815297069367393309833808663654185498448625987243433207631875181932881771823650301699606408886026242040774004943764073682617475930783 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (285734444518057937568988259447788090185340151049104912459935907687726864861059825109308095670533972720479163538672542064696607523446263622141203908998966610840609947772257 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G036082F01AtanShifted.lo) = N3.frac (285734444518057937568988259447788090185340151049104912459935907687726864861059825109308095670533972720479163538672542064696607523446263622141203908998966610840609947772257) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G036082F01AtanPositive.lo = N3.frac (285734444517871366236558895204837985338807524346524508787268396869832475921304193317973569696082355953109066892184751973000246436218058193863750539161868960556816430144159) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4ddbcfbcc5db309e
  have hBridge46 : q11EdgeS005G036082F01AtanPositive.hi = N3.frac (285734444518057937568988259447788090185340151049104912459935907687726864861059825109308095670533972720479163538672542064696607523446263622141203908998966610840609947772257) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5ffb59a562eb2f1e
  have hInt47 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (285734444517871366236558895204837985338807524346524508787268396869832475921304193317973569696082355953109066892184751973000246436218058193863750539161868960556816430144159 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (285734444517871366236558895204837985338807524346524508787268396869832475921304193317973569696082355953109066892184751973000246436218058193863750539161868960556816430144159 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G036082F01AtanShifted.hi) = q11EdgeS005G036082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (285734444518057937568988259447788090185340151049104912459935907687726864861059825109308095670533972720479163538672542064696607523446263622141203908998966610840609947772257 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (285734444518057937568988259447788090185340151049104912459935907687726864861059825109308095670533972720479163538672542064696607523446263622141203908998966610840609947772257 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G036082F01AtanShifted.lo) = q11EdgeS005G036082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G036082F01AtanValue_exact : atanI q11EdgeS005G036082F01AtanArgument = q11EdgeS005G036082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G036082F01AtanArgument q11EdgeS005G036082F01AtanMagnitude q11EdgeS005G036082F01AtanPositive q11EdgeS005G036082F01AtanValue
    q11EdgeS005G036082F01AtanMagnitude_exact q11EdgeS005G036082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082F01AtanArgument = N3.frac (929619851514633202819429) (132961966958450000000000) := by simp only [q11EdgeS005G036082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (132961966958450000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 132961966958450000000000 ≤ (929619851514633202819429 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G036082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G036082F01AtanPositive.lo = N3.frac (285734444517871366236558895204837985338807524346524508787268396869832475921304193317973569696082355953109066892184751973000246436218058193863750539161868960556816430144159) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4ddbcfbcc5db309e
  have hBridge10 : q11EdgeS005G036082F01AtanPositive.hi = N3.frac (285734444518057937568988259447788090185340151049104912459935907687726864861059825109308095670533972720479163538672542064696607523446263622141203908998966610840609947772257) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5ffb59a562eb2f1e
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1570906920508 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) ≤ (285734444517871366236558895204837985338807524346524508787268396869832475921304193317973569696082355953109066892184751973000246436218058193863750539161868960556816430144159 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 60810683700211145692044440156151283866625841750513029448326140234914549706643038820575175171537111578636332839420391845742497389240053405122240378122372440225656428560384 rfl
  have hInt13 : (285734444517871366236558895204837985338807524346524508787268396869832475921304193317973569696082355953109066892184751973000246436218058193863750539161868960556816430144159 : Int) * 1099511627776 < ((1570906920508 : Int)+1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 139181015427232580619186204773318122344852349661175682360314891226525265369106425866812115015122438061746819675941402043431481724677871304739933457141627559774343571439615 rfl
  have hBridge14 : (rdn q11EdgeS005G036082F01AtanPositive.lo) = N3.frac (1570906920508) 1099511627776 := root129_rdn_cert (1570906920508 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1570906920510 : Int)-1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) < (285734444518057937568988259447788090185340151049104912459935907687726864861059825109308095670533972720479163538672542064696607523446263622141203908998966610840609947772257 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 65956333988514914687693507387636932902290711992647817052833800781040245184412999651837625830907648344482097354128878110717792699984103124783843957856971359772639003410431 rfl
  have hInt17 : (285734444518057937568988259447788090185340151049104912459935907687726864861059825109308095670533972720479163538672542064696607523446263622141203908998966610840609947772257 : Int) * 1099511627776 ≤ (1570906920510 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 134035365138928811623537137541832473309187479419040894755807230680399569891336465035549664355751901295901055161232915778456186413933821585078329877407028640227360996589568 rfl
  have hBridge18 : (rup q11EdgeS005G036082F01AtanPositive.hi) = N3.frac (1570906920510) 1099511627776 := root129_rup_cert (1570906920510 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G036082F01AtanValue.lo = N3.frac (392726730127) (274877906944) := by simp only [q11EdgeS005G036082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G036082F01AtanValue.hi = N3.frac (785453460255) (549755813888) := by simp only [q11EdgeS005G036082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1570906920508 : Int) * 274877906944 = (392726730127 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G036082F01AtanPositive.lo) = q11EdgeS005G036082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1570906920510 : Int) * 549755813888 = (785453460255 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G036082F01AtanPositive.hi) = q11EdgeS005G036082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G036082F01 : EV := ⟨⟨((-709854919443 : Rat) / 1099511627776), ((-709854919439 : Rat) / 1099511627776)⟩, ⟨((356162564721 : Rat) / 1099511627776), ((712325129445 : Rat) / 2199023255552)⟩, ⟨((392726730127 : Rat) / 274877906944), ((785453460255 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G036082F01AtU_exact : edge q11EdgeS005G036082F01U q11EdgeS005G036082Y = q11EdgeS005G036082F01 := by
  refine q11Edge082_exact q11EdgeS005G036082F01U q11EdgeS005G036082Y q11EdgeS005G036082F01LogArgument q11EdgeS005G036082F01AtanArgument q11EdgeS005G036082F01LogValue q11EdgeS005G036082F01AtanValue q11EdgeS005G036082F01
    q11EdgeS005G036082F01LogArgument_exact q11EdgeS005G036082F01AtanArgument_exact q11EdgeS005G036082F01LogValue_exact q11EdgeS005G036082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082F01U = N3.frac (929619851514633202819429) (679239036534770486605000) := by simp only [q11EdgeS005G036082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 679239036534770486605000 ≤ (929619851514633202819429 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G036082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (135847807306954097321 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 135847807306954097321 ≤ (26592393391690000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G036082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G036082F01LogValue.lo = N3.frac (356162564721) (549755813888) := by simp only [q11EdgeS005G036082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G036082F01LogValue.hi = N3.frac (712325129445) (1099511627776) := by simp only [q11EdgeS005G036082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (356162564721 : Int) * (1099511627776 : Int) = (356162564721 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082F01LogValue.lo) = N3.frac (356162564721) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (712325129445 : Int) * (2199023255552 : Int) = (712325129445 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082F01LogValue.hi) = N3.frac (712325129445) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G036082F01AtanValue.lo = N3.frac (392726730127) (274877906944) := by simp only [q11EdgeS005G036082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G036082F01AtanValue.hi = N3.frac (785453460255) (549755813888) := by simp only [q11EdgeS005G036082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((356162564721 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-743349063055 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082F01LogValue.lo) - (1 : Rat)) = N3.frac (-743349063055) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (149366243741869486429925430788096000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (929619851514633202819429 : Int) * (-743349063055 : Int) * (149366243741869486429925430788096000 : Int) = (-138206409124146162787563266300019119 : Int) * 679239036534770486605000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G036082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082F01LogValue.lo) - (1 : Rat))) = N3.frac (-138206409124146162787563266300019119) (149366243741869486429925430788096000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (291730944808338840683448107008 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (26592393391690000000 : Int) * (392726730127 : Int) * (291730944808338840683448107008 : Int) = (81590185179447319019098671875 : Int) * 135847807306954097321 * 274877906944 := by decide +kernel
  have hBridge52 : (q11EdgeS005G036082Y * q11EdgeS005G036082F01AtanValue.lo) = N3.frac (81590185179447319019098671875) (291730944808338840683448107008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (149366243741869486429925430788096000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (291730944808338840683448107008 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (149366243741869486429925430788096000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-138206409124146162787563266300019119 : Int) * 291730944808338840683448107008 + (81590185179447319019098671875 : Int) * 149366243741869486429925430788096000) * (149366243741869486429925430788096000 : Int) = (-96432234312269135449784746300019119 : Int) * 149366243741869486429925430788096000 * 291730944808338840683448107008 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G036082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G036082Y * q11EdgeS005G036082F01AtanValue.lo)) = N3.frac (-96432234312269135449784746300019119) (149366243741869486429925430788096000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((712325129445 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1486698126107 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082F01LogValue.hi) - (1 : Rat)) = N3.frac (-1486698126107) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (1493662437418694864299254307880960000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (929619851514633202819429 : Int) * (-1486698126107 : Int) * (1493662437418694864299254307880960000 : Int) = (-1382064091238672768321088763391732903 : Int) * 679239036534770486605000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G036082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082F01LogValue.hi) - (1 : Rat))) = N3.frac (-1382064091238672768321088763391732903) (1493662437418694864299254307880960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (583461889616677681366896214016 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (26592393391690000000 : Int) * (785453460255 : Int) * (583461889616677681366896214016 : Int) = (163180370359102391111569921875 : Int) * 135847807306954097321 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G036082Y * q11EdgeS005G036082F01AtanValue.hi) = N3.frac (163180370359102391111569921875) (583461889616677681366896214016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1493662437418694864299254307880960000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (583461889616677681366896214016 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1493662437418694864299254307880960000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-1382064091238672768321088763391732903 : Int) * 583461889616677681366896214016 + (163180370359102391111569921875 : Int) * 1493662437418694864299254307880960000) * (1493662437418694864299254307880960000 : Int) = (-964322343119370647075469763391732903 : Int) * 1493662437418694864299254307880960000 * 583461889616677681366896214016 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G036082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G036082Y * q11EdgeS005G036082F01AtanValue.hi)) = N3.frac (-964322343119370647075469763391732903) (1493662437418694864299254307880960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (149366243741869486429925430788096000 : Nat) := by decide +kernel
  have hInt79 : (-709854919443 : Int) * 149366243741869486429925430788096000 ≤ (-96432234312269135449784746300019119 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-96432234312269135449784746300019119 : Int) * 1099511627776 < ((-709854919443 : Int)+1) * 149366243741869486429925430788096000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G036082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G036082Y * q11EdgeS005G036082F01AtanValue.lo))) = N3.frac (-709854919443) 1099511627776 := root129_rdn_cert (-709854919443 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1493662437418694864299254307880960000 : Nat) := by decide +kernel
  have hInt83 : ((-709854919439 : Int)-1) * 1493662437418694864299254307880960000 < (-964322343119370647075469763391732903 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-964322343119370647075469763391732903 : Int) * 1099511627776 ≤ (-709854919439 : Int) * 1493662437418694864299254307880960000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G036082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G036082Y * q11EdgeS005G036082F01AtanValue.hi))) = N3.frac (-709854919439) 1099511627776 := root129_rup_cert (-709854919439 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G036082F01.g.lo = N3.frac (-709854919443) (1099511627776) := by simp only [q11EdgeS005G036082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-709854919443 : Int) * 1099511627776 = (-709854919443 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G036082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G036082Y * q11EdgeS005G036082F01AtanValue.lo))) = q11EdgeS005G036082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G036082F01.g.hi = N3.frac (-709854919439) (1099511627776) := by simp only [q11EdgeS005G036082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-709854919439 : Int) * 1099511627776 = (-709854919439 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G036082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G036082Y * q11EdgeS005G036082F01AtanValue.hi))) = q11EdgeS005G036082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G036082F01.l.lo = N3.frac (356162564721) (1099511627776) := by simp only [q11EdgeS005G036082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (356162564721 : Int) * 1099511627776 = (356162564721 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082F01LogValue.lo) = q11EdgeS005G036082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G036082F01.l.hi = N3.frac (712325129445) (2199023255552) := by simp only [q11EdgeS005G036082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (712325129445 : Int) * 2199023255552 = (712325129445 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082F01LogValue.hi) = q11EdgeS005G036082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G036082F01.a.lo = N3.frac (392726730127) (274877906944) := by simp only [q11EdgeS005G036082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (392726730127 : Int) * 274877906944 = (392726730127 : Int) * 274877906944 := by decide +kernel
  have hBridge110 : q11EdgeS005G036082F01AtanValue.lo = q11EdgeS005G036082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G036082F01.a.hi = N3.frac (785453460255) (549755813888) := by simp only [q11EdgeS005G036082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (785453460255 : Int) * 549755813888 = (785453460255 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G036082F01AtanValue.hi = q11EdgeS005G036082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G036082F01_exact : edge (q11EdgeS005G036082X + frequencyEdge 1) q11EdgeS005G036082Y = q11EdgeS005G036082F01 := by
  rw [q11EdgeS005G036082F01U_exact]
  exact q11EdgeS005G036082F01AtU_exact

end Li2Lean.P0.Q11Data
end
