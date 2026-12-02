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

def q11EdgeS005G036082F03U : Rat := ((2288097924584174176029429 : Rat) / 679239036534770486605000)
def q11EdgeS005G036082F03LogArgument : Rat := ((5253070997143865164739979986050454299651874066041 : Rat) / 461365668752683275891641698903748484426025000000)
def q11EdgeS005G036082F03AtanArgument : Rat := ((99482518460181485914323 : Rat) / 5780955085150000000000)
theorem q11EdgeS005G036082F03U_exact : q11EdgeS005G036082X + frequencyEdge 3 = q11EdgeS005G036082F03U := by
  have hBridge1 : q11EdgeS005G036082X = N3.frac (-89238703287522527088071) (679239036534770486605000) := by simp only [q11EdgeS005G036082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-89238703287522527088071 : Int) * 2 + (7 : Int) * 679239036534770486605000) * (679239036534770486605000 : Int) = (2288097924584174176029429 : Int) * 679239036534770486605000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G036082X + frequencyEdge 3) = N3.frac (2288097924584174176029429) (679239036534770486605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G036082F03U = N3.frac (2288097924584174176029429) (679239036534770486605000) := by simp only [q11EdgeS005G036082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2288097924584174176029429 : Int) * 679239036534770486605000 = (2288097924584174176029429 : Int) * 679239036534770486605000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G036082X + frequencyEdge 3) = q11EdgeS005G036082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G036082F03LogArgument_exact : q11EdgeS005G036082F03U ^ 2 + q11EdgeS005G036082Y ^ 2 = q11EdgeS005G036082F03LogArgument := by
  have hBridge1 : q11EdgeS005G036082F03U = N3.frac (2288097924584174176029429) (679239036534770486605000) := by simp only [q11EdgeS005G036082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (461365668752683275891641698903748484426025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2288097924584174176029429 : Int) * (2288097924584174176029429 : Int) * (461365668752683275891641698903748484426025000000 : Int) = (5235392112486405215195953583550454299651874066041 : Int) * 679239036534770486605000 * 679239036534770486605000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082F03U * q11EdgeS005G036082F03U) = N3.frac (5235392112486405215195953583550454299651874066041) (461365668752683275891641698903748484426025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082F03U ^ 2) = (q11EdgeS005G036082F03U * q11EdgeS005G036082F03U) := pow_two q11EdgeS005G036082F03U
  have hBridge8 : (q11EdgeS005G036082F03U ^ 2) = N3.frac (5235392112486405215195953583550454299651874066041) (461365668752683275891641698903748484426025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((5235392112486405215195953583550454299651874066041 : Int) * 18454626750107331035665667956149939377041 + (707155386298397981761056100000000000000 : Int) * 461365668752683275891641698903748484426025000000) * (461365668752683275891641698903748484426025000000 : Int) = (5253070997143865164739979986050454299651874066041 : Int) * 461365668752683275891641698903748484426025000000 * 18454626750107331035665667956149939377041 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G036082F03U ^ 2) + (q11EdgeS005G036082Y ^ 2)) = N3.frac (5253070997143865164739979986050454299651874066041) (461365668752683275891641698903748484426025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G036082F03LogArgument = N3.frac (5253070997143865164739979986050454299651874066041) (461365668752683275891641698903748484426025000000) := by simp only [q11EdgeS005G036082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (461365668752683275891641698903748484426025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (461365668752683275891641698903748484426025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5253070997143865164739979986050454299651874066041 : Int) * 461365668752683275891641698903748484426025000000 = (5253070997143865164739979986050454299651874066041 : Int) * 461365668752683275891641698903748484426025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G036082F03U ^ 2) + (q11EdgeS005G036082Y ^ 2)) = q11EdgeS005G036082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G036082F03AtanArgument_exact : q11EdgeS005G036082F03U / q11EdgeS005G036082Y = q11EdgeS005G036082F03AtanArgument := by
  have hBridge1 : q11EdgeS005G036082F03U = N3.frac (2288097924584174176029429) (679239036534770486605000) := by simp only [q11EdgeS005G036082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082Y = N3.frac (26592393391690000000) (135847807306954097321) := by simp only [q11EdgeS005G036082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (5780955085150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (26592393391690000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (2288097924584174176029429 : Int) * 135847807306954097321 * (5780955085150000000000 : Int) = (99482518460181485914323 : Int) * 679239036534770486605000 * (26592393391690000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082F03U / q11EdgeS005G036082Y) = N3.frac (99482518460181485914323) (5780955085150000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G036082F03AtanArgument = N3.frac (99482518460181485914323) (5780955085150000000000) := by simp only [q11EdgeS005G036082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (5780955085150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (5780955085150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (99482518460181485914323 : Int) * 5780955085150000000000 = (99482518460181485914323 : Int) * 5780955085150000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G036082F03U / q11EdgeS005G036082Y) = q11EdgeS005G036082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G036082F03LogK : Int := 4
def q11EdgeS005G036082F03LogDown : Rat := ((97804278317 : Rat) / 137438953472)
def q11EdgeS005G036082F03LogUp : Rat := ((782434226537 : Rat) / 1099511627776)
def q11EdgeS005G036082F03LogY : Rat := ((-39634675155 : Rat) / 235243231789)
theorem q11EdgeS005G036082F03LogK_exact : logRed q11EdgeS005G036082F03LogArgument = q11EdgeS005G036082F03LogK := by
  have hBridge1 : q11EdgeS005G036082F03LogArgument = N3.frac (5253070997143865164739979986050454299651874066041) (461365668752683275891641698903748484426025000000) := by simp only [q11EdgeS005G036082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (461365668752683275891641698903748484426025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (93286869635192817175150157560912494811697511561 : Int) * 5253070997143865164739979986050454299651874066041 + (-1062156511601345782434572783757460914722011272347 : Int) * 461365668752683275891641698903748484426025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G036082F03LogArgument.num = (5253070997143865164739979986050454299651874066041 : Int) ∧ q11EdgeS005G036082F03LogArgument.den = (461365668752683275891641698903748484426025000000 : Nat) := N3.canonical hInt2 (93286869635192817175150157560912494811697511561) (-1062156511601345782434572783757460914722011272347) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 161 ≤ 5253070997143865164739979986050454299651874066041 := by decide +kernel
  have hInt6 : (5253070997143865164739979986050454299651874066041 : Nat) < 2 ^ (161 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 5253070997143865164739979986050454299651874066041 = 161 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 158 ≤ 461365668752683275891641698903748484426025000000 := by decide +kernel
  have hInt9 : (461365668752683275891641698903748484426025000000 : Nat) < 2 ^ (158 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 461365668752683275891641698903748484426025000000 = 158 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (461365668752683275891641698903748484426025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3690925350021466207133133591229987875408200000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5253070997143865164739979986050454299651874066041 : Int) * 1 * (3690925350021466207133133591229987875408200000000 : Int) = (5253070997143865164739979986050454299651874066041 : Int) * 461365668752683275891641698903748484426025000000 * (8 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G036082F03LogArgument / pow2z (3 : Int)) = N3.frac (5253070997143865164739979986050454299651874066041) (3690925350021466207133133591229987875408200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3 : Int) := by decide +kernel
  have hInt40 : 0 < (3690925350021466207133133591229987875408200000000 : Int) := by decide +kernel
  have hInt41 : (4 : Int) * 3690925350021466207133133591229987875408200000000 < (5253070997143865164739979986050454299651874066041 : Int) * 3 := by decide +kernel
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS005G036082F03LogArgument / pow2z (3 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (161 : Int) - 158 = 3 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G036082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G036082F03LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 5253070997143865164739979986050454299651874066041 : Int) - (Nat.log2 461365668752683275891641698903748484426025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS005G036082F03LogArgument (3) he hBridge42
theorem q11EdgeS005G036082F03LogDown_exact : rdn (q11EdgeS005G036082F03LogArgument / pow2z q11EdgeS005G036082F03LogK) = q11EdgeS005G036082F03LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G036082F03LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G036082F03LogK]
  have hBridge8 : pow2z q11EdgeS005G036082F03LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082F03LogArgument = N3.frac (5253070997143865164739979986050454299651874066041) (461365668752683275891641698903748484426025000000) := by simp only [q11EdgeS005G036082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (461365668752683275891641698903748484426025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (7381850700042932414266267182459975750816400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5253070997143865164739979986050454299651874066041 : Int) * 1 * (7381850700042932414266267182459975750816400000000 : Int) = (5253070997143865164739979986050454299651874066041 : Int) * 461365668752683275891641698903748484426025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082F03LogArgument / pow2z q11EdgeS005G036082F03LogK) = N3.frac (5253070997143865164739979986050454299651874066041) (7381850700042932414266267182459975750816400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (7381850700042932414266267182459975750816400000000 : Nat) := by decide +kernel
  have hInt17 : (782434226536 : Int) * 7381850700042932414266267182459975750816400000000 ≤ (5253070997143865164739979986050454299651874066041 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (5253070997143865164739979986050454299651874066041 : Int) * 1099511627776 < ((782434226536 : Int)+1) * 7381850700042932414266267182459975750816400000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G036082F03LogArgument / pow2z q11EdgeS005G036082F03LogK)) = N3.frac (782434226536) 1099511627776 := root129_rdn_cert (782434226536 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G036082F03LogDown = N3.frac (97804278317) (137438953472) := by simp only [q11EdgeS005G036082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (782434226536 : Int) * 137438953472 = (97804278317 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G036082F03LogArgument / pow2z q11EdgeS005G036082F03LogK)) = q11EdgeS005G036082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G036082F03LogUp_exact : rup (q11EdgeS005G036082F03LogArgument / pow2z q11EdgeS005G036082F03LogK) = q11EdgeS005G036082F03LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G036082F03LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G036082F03LogK]
  have hBridge8 : pow2z q11EdgeS005G036082F03LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082F03LogArgument = N3.frac (5253070997143865164739979986050454299651874066041) (461365668752683275891641698903748484426025000000) := by simp only [q11EdgeS005G036082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (461365668752683275891641698903748484426025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (7381850700042932414266267182459975750816400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5253070997143865164739979986050454299651874066041 : Int) * 1 * (7381850700042932414266267182459975750816400000000 : Int) = (5253070997143865164739979986050454299651874066041 : Int) * 461365668752683275891641698903748484426025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082F03LogArgument / pow2z q11EdgeS005G036082F03LogK) = N3.frac (5253070997143865164739979986050454299651874066041) (7381850700042932414266267182459975750816400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (7381850700042932414266267182459975750816400000000 : Nat) := by decide +kernel
  have hInt17 : ((782434226537 : Int)-1) * 7381850700042932414266267182459975750816400000000 < (5253070997143865164739979986050454299651874066041 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (5253070997143865164739979986050454299651874066041 : Int) * 1099511627776 ≤ (782434226537 : Int) * 7381850700042932414266267182459975750816400000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G036082F03LogArgument / pow2z q11EdgeS005G036082F03LogK)) = N3.frac (782434226537) 1099511627776 := root129_rup_cert (782434226537 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G036082F03LogUp = N3.frac (782434226537) (1099511627776) := by simp only [q11EdgeS005G036082F03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (782434226537 : Int) * 1099511627776 = (782434226537 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G036082F03LogArgument / pow2z q11EdgeS005G036082F03LogK)) = q11EdgeS005G036082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G036082F03LogY_exact : logCoordinate q11EdgeS005G036082F03LogDown = q11EdgeS005G036082F03LogY := by
  have hBridge1 : q11EdgeS005G036082F03LogDown = N3.frac (97804278317) (137438953472) := by simp only [q11EdgeS005G036082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((97804278317 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-39634675155 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G036082F03LogDown - (1 : Rat)) = N3.frac (-39634675155) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((97804278317 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (235243231789 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G036082F03LogDown + (1 : Rat)) = N3.frac (235243231789) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (235243231789 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (235243231789 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-39634675155 : Int) * 137438953472 * (235243231789 : Int) = (-39634675155 : Int) * 137438953472 * (235243231789 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G036082F03LogDown - (1 : Rat)) / (q11EdgeS005G036082F03LogDown + (1 : Rat))) = N3.frac (-39634675155) (235243231789) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G036082F03LogDown = ((q11EdgeS005G036082F03LogDown - (1 : Rat)) / (q11EdgeS005G036082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G036082F03LogDown = N3.frac (-39634675155) (235243231789) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G036082F03LogY = N3.frac (-39634675155) (235243231789) := by simp only [q11EdgeS005G036082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (235243231789 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (235243231789 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-39634675155 : Int) * 235243231789 = (-39634675155 : Int) * 235243231789 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G036082F03LogDown = q11EdgeS005G036082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G036082F03LogH0 : Rat := ((40348087405243326451797671688269616245151046573369434947732501034530773988034805498740693426120675093164037119120252 : Rat) / 39963369322309446605727920754468634802188342390994147485460249179179129455647935746504565770045047321068247870468277)
def q11EdgeS005G036082F03LogH1 : Rat := ((734705428188499198746850483030830662465841777917250814713894662792377627371981998108218347917 : Rat) / 2166452028875263536115623905600189982671184934653885343331616515961858662642568830620892967111)
def q11EdgeS005G036082F03LogH2 : Rat := ((13320062977826287980238820350133461330549205901769240943222407590277472 : Rat) / 65247451367609225304407044978143984309074199954022327028724143356692985)
def q11EdgeS005G036082F03LogH3 : Rat := ((34447949185045450692208374537211352926255632551 : Rat) / 235808401195684920463616332623548809484573660957)
def q11EdgeS005G036082F03LogH4 : Rat := ((622871326399646350011956 : Rat) / 5478598432150784833911579)
def q11EdgeS005G036082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G036082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G036082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G036082F03LogP1 : Rat := ((1570907474642374274025 : Rat) / 55339378102533180140521)
def q11EdgeS005G036082F03LogP2 : Rat := ((2467750293887281772755037833629145789700625 : Rat) / 3062446768775128837189822501604529993306151441)
def q11EdgeS005G036082F03LogP3 : Rat := ((3876607382218446753875681527954926117815275292711074306463765625 : Rat) / 169473899656127857933524792151023335867725194685772277996686086640761)
def q11EdgeS005G036082F03LogP4 : Rat := ((6089791512980765559166877006592142150215968916541463435804091662189273058327125390625 : Rat) / 9378580211581227429071964959308181743165302747419417070699638597237483388063068530826376481)
def q11EdgeS005G036082F03LogP5 : Rat := ((9566499006755178037251661942752889174380788738161252671927655180299947823576309036053360685017878916015625 : Rat) / 519004796393629176697765204603488763664783667415508408902081158171157525398025139564994360649935679494392829486601)
def q11EdgeS005G036082F03LogP6 : Rat := ((15028084795870558521344527227381034485829078644156681634116854008542124591631766738985170059136170933995800276102141054931640625 : Rat) / 28721402664655294083528824634432735671291135008238670893524358409076821888247025439249488397873695359544398238359059268868542713466659121)
theorem q11EdgeS005G036082F03LogH6_exact : hsum (q11EdgeS005G036082F03LogY ^ 2) 6 0 = q11EdgeS005G036082F03LogH6 := by
  have hBridge1 : q11EdgeS005G036082F03LogY = N3.frac (-39634675155) (235243231789) := by simp only [q11EdgeS005G036082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (235243231789 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (235243231789 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (55339378102533180140521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-39634675155 : Int) * (-39634675155 : Int) * (55339378102533180140521 : Int) = (1570907474642374274025 : Int) * 235243231789 * 235243231789 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082F03LogY * q11EdgeS005G036082F03LogY) = N3.frac (1570907474642374274025) (55339378102533180140521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082F03LogY ^ 2) = (q11EdgeS005G036082F03LogY * q11EdgeS005G036082F03LogY) := pow_two q11EdgeS005G036082F03LogY
  have hBridge8 : (q11EdgeS005G036082F03LogY ^ 2) = N3.frac (1570907474642374274025) (55339378102533180140521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082F03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G036082F03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G036082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G036082F03LogH5_exact : hsum (q11EdgeS005G036082F03LogY ^ 2) 5 1 = q11EdgeS005G036082F03LogH5 := by
  have hBridge1 : q11EdgeS005G036082F03LogY = N3.frac (-39634675155) (235243231789) := by simp only [q11EdgeS005G036082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (235243231789 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (235243231789 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (55339378102533180140521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-39634675155 : Int) * (-39634675155 : Int) * (55339378102533180140521 : Int) = (1570907474642374274025 : Int) * 235243231789 * 235243231789 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082F03LogY * q11EdgeS005G036082F03LogY) = N3.frac (1570907474642374274025) (55339378102533180140521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082F03LogY ^ 2) = (q11EdgeS005G036082F03LogY * q11EdgeS005G036082F03LogY) := pow_two q11EdgeS005G036082F03LogY
  have hBridge8 : (q11EdgeS005G036082F03LogY ^ 2) = N3.frac (1570907474642374274025) (55339378102533180140521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082F03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G036082F03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G036082F03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G036082F03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (55339378102533180140521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1570907474642374274025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 55339378102533180140521 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G036082F03LogY ^ 2) * q11EdgeS005G036082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G036082F03LogY ^ 2) * q11EdgeS005G036082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G036082F03LogY ^ 2) * q11EdgeS005G036082F03LogH6)) = q11EdgeS005G036082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G036082F03LogY ^ 2) 5 0 q11EdgeS005G036082F03LogH6 q11EdgeS005G036082F03LogH5 q11EdgeS005G036082F03LogH6_exact hBridge32
theorem q11EdgeS005G036082F03LogH4_exact : hsum (q11EdgeS005G036082F03LogY ^ 2) 4 2 = q11EdgeS005G036082F03LogH4 := by
  have hBridge1 : q11EdgeS005G036082F03LogY = N3.frac (-39634675155) (235243231789) := by simp only [q11EdgeS005G036082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (235243231789 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (235243231789 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (55339378102533180140521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-39634675155 : Int) * (-39634675155 : Int) * (55339378102533180140521 : Int) = (1570907474642374274025 : Int) * 235243231789 * 235243231789 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082F03LogY * q11EdgeS005G036082F03LogY) = N3.frac (1570907474642374274025) (55339378102533180140521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082F03LogY ^ 2) = (q11EdgeS005G036082F03LogY * q11EdgeS005G036082F03LogY) := pow_two q11EdgeS005G036082F03LogY
  have hBridge8 : (q11EdgeS005G036082F03LogY ^ 2) = N3.frac (1570907474642374274025) (55339378102533180140521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082F03LogH4 = N3.frac (622871326399646350011956) (5478598432150784833911579) := by simp only [q11EdgeS005G036082F03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G036082F03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G036082F03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (55339378102533180140521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (608733159127864981545731 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1570907474642374274025 : Int) * (1 : Int) * (608733159127864981545731 : Int) = (1570907474642374274025 : Int) * 55339378102533180140521 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G036082F03LogY ^ 2) * q11EdgeS005G036082F03LogH5) = N3.frac (1570907474642374274025) (608733159127864981545731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (608733159127864981545731 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (5478598432150784833911579 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 608733159127864981545731 + (1570907474642374274025 : Int) * 9) * (5478598432150784833911579 : Int) = (622871326399646350011956 : Int) * 9 * 608733159127864981545731 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G036082F03LogY ^ 2) * q11EdgeS005G036082F03LogH5)) = N3.frac (622871326399646350011956) (5478598432150784833911579) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5478598432150784833911579 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5478598432150784833911579 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (622871326399646350011956 : Int) * 5478598432150784833911579 = (622871326399646350011956 : Int) * 5478598432150784833911579 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G036082F03LogY ^ 2) * q11EdgeS005G036082F03LogH5)) = q11EdgeS005G036082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G036082F03LogY ^ 2) 4 1 q11EdgeS005G036082F03LogH5 q11EdgeS005G036082F03LogH4 q11EdgeS005G036082F03LogH5_exact hBridge32
theorem q11EdgeS005G036082F03LogH3_exact : hsum (q11EdgeS005G036082F03LogY ^ 2) 3 3 = q11EdgeS005G036082F03LogH3 := by
  have hBridge1 : q11EdgeS005G036082F03LogY = N3.frac (-39634675155) (235243231789) := by simp only [q11EdgeS005G036082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (235243231789 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (235243231789 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (55339378102533180140521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-39634675155 : Int) * (-39634675155 : Int) * (55339378102533180140521 : Int) = (1570907474642374274025 : Int) * 235243231789 * 235243231789 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082F03LogY * q11EdgeS005G036082F03LogY) = N3.frac (1570907474642374274025) (55339378102533180140521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082F03LogY ^ 2) = (q11EdgeS005G036082F03LogY * q11EdgeS005G036082F03LogY) := pow_two q11EdgeS005G036082F03LogY
  have hBridge8 : (q11EdgeS005G036082F03LogY ^ 2) = N3.frac (1570907474642374274025) (55339378102533180140521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082F03LogH3 = N3.frac (34447949185045450692208374537211352926255632551) (235808401195684920463616332623548809484573660957) := by simp only [q11EdgeS005G036082F03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G036082F03LogH4 = N3.frac (622871326399646350011956) (5478598432150784833911579) := by simp only [q11EdgeS005G036082F03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (55339378102533180140521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (5478598432150784833911579 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (33686914456526417209088047517649829926367665851 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1570907474642374274025 : Int) * (622871326399646350011956 : Int) * (33686914456526417209088047517649829926367665851 : Int) = (108719246931290497588618145651646142841138100 : Int) * 55339378102533180140521 * 5478598432150784833911579 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G036082F03LogY ^ 2) * q11EdgeS005G036082F03LogH4) = N3.frac (108719246931290497588618145651646142841138100) (33686914456526417209088047517649829926367665851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (33686914456526417209088047517649829926367665851 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (235808401195684920463616332623548809484573660957 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 33686914456526417209088047517649829926367665851 + (108719246931290497588618145651646142841138100 : Int) * 7) * (235808401195684920463616332623548809484573660957 : Int) = (34447949185045450692208374537211352926255632551 : Int) * 7 * 33686914456526417209088047517649829926367665851 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G036082F03LogY ^ 2) * q11EdgeS005G036082F03LogH4)) = N3.frac (34447949185045450692208374537211352926255632551) (235808401195684920463616332623548809484573660957) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (235808401195684920463616332623548809484573660957 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (235808401195684920463616332623548809484573660957 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (34447949185045450692208374537211352926255632551 : Int) * 235808401195684920463616332623548809484573660957 = (34447949185045450692208374537211352926255632551 : Int) * 235808401195684920463616332623548809484573660957 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G036082F03LogY ^ 2) * q11EdgeS005G036082F03LogH4)) = q11EdgeS005G036082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G036082F03LogY ^ 2) 3 2 q11EdgeS005G036082F03LogH4 q11EdgeS005G036082F03LogH3 q11EdgeS005G036082F03LogH4_exact hBridge32
theorem q11EdgeS005G036082F03LogH2_exact : hsum (q11EdgeS005G036082F03LogY ^ 2) 2 4 = q11EdgeS005G036082F03LogH2 := by
  have hBridge1 : q11EdgeS005G036082F03LogY = N3.frac (-39634675155) (235243231789) := by simp only [q11EdgeS005G036082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (235243231789 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (235243231789 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (55339378102533180140521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-39634675155 : Int) * (-39634675155 : Int) * (55339378102533180140521 : Int) = (1570907474642374274025 : Int) * 235243231789 * 235243231789 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082F03LogY * q11EdgeS005G036082F03LogY) = N3.frac (1570907474642374274025) (55339378102533180140521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082F03LogY ^ 2) = (q11EdgeS005G036082F03LogY * q11EdgeS005G036082F03LogY) := pow_two q11EdgeS005G036082F03LogY
  have hBridge8 : (q11EdgeS005G036082F03LogY ^ 2) = N3.frac (1570907474642374274025) (55339378102533180140521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082F03LogH2 = N3.frac (13320062977826287980238820350133461330549205901769240943222407590277472) (65247451367609225304407044978143984309074199954022327028724143356692985) := by simp only [q11EdgeS005G036082F03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G036082F03LogH3 = N3.frac (34447949185045450692208374537211352926255632551) (235808401195684920463616332623548809484573660957) := by simp only [q11EdgeS005G036082F03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (55339378102533180140521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (235808401195684920463616332623548809484573660957 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (13049490273521845060881408995628796861814839990804465405744828671338597 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1570907474642374274025 : Int) * (34447949185045450692208374537211352926255632551 : Int) * (13049490273521845060881408995628796861814839990804465405744828671338597 : Int) = (54114540860888583871482270900932893746873182192955107495515783787775 : Int) * 55339378102533180140521 * 235808401195684920463616332623548809484573660957 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G036082F03LogY ^ 2) * q11EdgeS005G036082F03LogH3) = N3.frac (54114540860888583871482270900932893746873182192955107495515783787775) (13049490273521845060881408995628796861814839990804465405744828671338597) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (13049490273521845060881408995628796861814839990804465405744828671338597 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (65247451367609225304407044978143984309074199954022327028724143356692985 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 13049490273521845060881408995628796861814839990804465405744828671338597 + (54114540860888583871482270900932893746873182192955107495515783787775 : Int) * 5) * (65247451367609225304407044978143984309074199954022327028724143356692985 : Int) = (13320062977826287980238820350133461330549205901769240943222407590277472 : Int) * 5 * 13049490273521845060881408995628796861814839990804465405744828671338597 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G036082F03LogY ^ 2) * q11EdgeS005G036082F03LogH3)) = N3.frac (13320062977826287980238820350133461330549205901769240943222407590277472) (65247451367609225304407044978143984309074199954022327028724143356692985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (65247451367609225304407044978143984309074199954022327028724143356692985 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (65247451367609225304407044978143984309074199954022327028724143356692985 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (13320062977826287980238820350133461330549205901769240943222407590277472 : Int) * 65247451367609225304407044978143984309074199954022327028724143356692985 = (13320062977826287980238820350133461330549205901769240943222407590277472 : Int) * 65247451367609225304407044978143984309074199954022327028724143356692985 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G036082F03LogY ^ 2) * q11EdgeS005G036082F03LogH3)) = q11EdgeS005G036082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G036082F03LogY ^ 2) 2 3 q11EdgeS005G036082F03LogH3 q11EdgeS005G036082F03LogH2 q11EdgeS005G036082F03LogH3_exact hBridge32
theorem q11EdgeS005G036082F03LogH1_exact : hsum (q11EdgeS005G036082F03LogY ^ 2) 1 5 = q11EdgeS005G036082F03LogH1 := by
  have hBridge1 : q11EdgeS005G036082F03LogY = N3.frac (-39634675155) (235243231789) := by simp only [q11EdgeS005G036082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (235243231789 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (235243231789 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (55339378102533180140521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-39634675155 : Int) * (-39634675155 : Int) * (55339378102533180140521 : Int) = (1570907474642374274025 : Int) * 235243231789 * 235243231789 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082F03LogY * q11EdgeS005G036082F03LogY) = N3.frac (1570907474642374274025) (55339378102533180140521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082F03LogY ^ 2) = (q11EdgeS005G036082F03LogY * q11EdgeS005G036082F03LogY) := pow_two q11EdgeS005G036082F03LogY
  have hBridge8 : (q11EdgeS005G036082F03LogY ^ 2) = N3.frac (1570907474642374274025) (55339378102533180140521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082F03LogH1 = N3.frac (734705428188499198746850483030830662465841777917250814713894662792377627371981998108218347917) (2166452028875263536115623905600189982671184934653885343331616515961858662642568830620892967111) := by simp only [q11EdgeS005G036082F03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G036082F03LogH2 = N3.frac (13320062977826287980238820350133461330549205901769240943222407590277472) (65247451367609225304407044978143984309074199954022327028724143356692985) := by simp only [q11EdgeS005G036082F03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (55339378102533180140521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (65247451367609225304407044978143984309074199954022327028724143356692985 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (722150676291754512038541301866729994223728311551295114443872171987286220880856276873630989037 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1570907474642374274025 : Int) * (13320062977826287980238820350133461330549205901769240943222407590277472 : Int) * (722150676291754512038541301866729994223728311551295114443872171987286220880856276873630989037 : Int) = (4184917298914895569436393721366889414037822121985233423340830268363802163708573744862452960 : Int) * 55339378102533180140521 * 65247451367609225304407044978143984309074199954022327028724143356692985 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G036082F03LogY ^ 2) * q11EdgeS005G036082F03LogH2) = N3.frac (4184917298914895569436393721366889414037822121985233423340830268363802163708573744862452960) (722150676291754512038541301866729994223728311551295114443872171987286220880856276873630989037) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (722150676291754512038541301866729994223728311551295114443872171987286220880856276873630989037 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2166452028875263536115623905600189982671184934653885343331616515961858662642568830620892967111 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 722150676291754512038541301866729994223728311551295114443872171987286220880856276873630989037 + (4184917298914895569436393721366889414037822121985233423340830268363802163708573744862452960 : Int) * 3) * (2166452028875263536115623905600189982671184934653885343331616515961858662642568830620892967111 : Int) = (734705428188499198746850483030830662465841777917250814713894662792377627371981998108218347917 : Int) * 3 * 722150676291754512038541301866729994223728311551295114443872171987286220880856276873630989037 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G036082F03LogY ^ 2) * q11EdgeS005G036082F03LogH2)) = N3.frac (734705428188499198746850483030830662465841777917250814713894662792377627371981998108218347917) (2166452028875263536115623905600189982671184934653885343331616515961858662642568830620892967111) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2166452028875263536115623905600189982671184934653885343331616515961858662642568830620892967111 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2166452028875263536115623905600189982671184934653885343331616515961858662642568830620892967111 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (734705428188499198746850483030830662465841777917250814713894662792377627371981998108218347917 : Int) * 2166452028875263536115623905600189982671184934653885343331616515961858662642568830620892967111 = (734705428188499198746850483030830662465841777917250814713894662792377627371981998108218347917 : Int) * 2166452028875263536115623905600189982671184934653885343331616515961858662642568830620892967111 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G036082F03LogY ^ 2) * q11EdgeS005G036082F03LogH2)) = q11EdgeS005G036082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G036082F03LogY ^ 2) 1 4 q11EdgeS005G036082F03LogH2 q11EdgeS005G036082F03LogH1 q11EdgeS005G036082F03LogH2_exact hBridge32
theorem q11EdgeS005G036082F03LogH0_exact : hsum (q11EdgeS005G036082F03LogY ^ 2) 0 6 = q11EdgeS005G036082F03LogH0 := by
  have hBridge1 : q11EdgeS005G036082F03LogY = N3.frac (-39634675155) (235243231789) := by simp only [q11EdgeS005G036082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (235243231789 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (235243231789 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (55339378102533180140521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-39634675155 : Int) * (-39634675155 : Int) * (55339378102533180140521 : Int) = (1570907474642374274025 : Int) * 235243231789 * 235243231789 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082F03LogY * q11EdgeS005G036082F03LogY) = N3.frac (1570907474642374274025) (55339378102533180140521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082F03LogY ^ 2) = (q11EdgeS005G036082F03LogY * q11EdgeS005G036082F03LogY) := pow_two q11EdgeS005G036082F03LogY
  have hBridge8 : (q11EdgeS005G036082F03LogY ^ 2) = N3.frac (1570907474642374274025) (55339378102533180140521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082F03LogH0 = N3.frac (40348087405243326451797671688269616245151046573369434947732501034530773988034805498740693426120675093164037119120252) (39963369322309446605727920754468634802188342390994147485460249179179129455647935746504565770045047321068247870468277) := by simp only [q11EdgeS005G036082F03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G036082F03LogH1 = N3.frac (734705428188499198746850483030830662465841777917250814713894662792377627371981998108218347917) (2166452028875263536115623905600189982671184934653885343331616515961858662642568830620892967111) := by simp only [q11EdgeS005G036082F03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (55339378102533180140521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2166452028875263536115623905600189982671184934653885343331616515961858662642568830620892967111 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (39963369322309446605727920754468634802188342390994147485460249179179129455647935746504565770045047321068247870468277 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1570907474642374274025 : Int) * (734705428188499198746850483030830662465841777917250814713894662792377627371981998108218347917 : Int) * (39963369322309446605727920754468634802188342390994147485460249179179129455647935746504565770045047321068247870468277 : Int) = (384718082933879846069750933800981442962704182375287462272251855351644532386869752236127656075627772095789248651975 : Int) * 55339378102533180140521 * 2166452028875263536115623905600189982671184934653885343331616515961858662642568830620892967111 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G036082F03LogY ^ 2) * q11EdgeS005G036082F03LogH1) = N3.frac (384718082933879846069750933800981442962704182375287462272251855351644532386869752236127656075627772095789248651975) (39963369322309446605727920754468634802188342390994147485460249179179129455647935746504565770045047321068247870468277) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (39963369322309446605727920754468634802188342390994147485460249179179129455647935746504565770045047321068247870468277 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (39963369322309446605727920754468634802188342390994147485460249179179129455647935746504565770045047321068247870468277 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 39963369322309446605727920754468634802188342390994147485460249179179129455647935746504565770045047321068247870468277 + (384718082933879846069750933800981442962704182375287462272251855351644532386869752236127656075627772095789248651975 : Int) * 1) * (39963369322309446605727920754468634802188342390994147485460249179179129455647935746504565770045047321068247870468277 : Int) = (40348087405243326451797671688269616245151046573369434947732501034530773988034805498740693426120675093164037119120252 : Int) * 1 * 39963369322309446605727920754468634802188342390994147485460249179179129455647935746504565770045047321068247870468277 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G036082F03LogY ^ 2) * q11EdgeS005G036082F03LogH1)) = N3.frac (40348087405243326451797671688269616245151046573369434947732501034530773988034805498740693426120675093164037119120252) (39963369322309446605727920754468634802188342390994147485460249179179129455647935746504565770045047321068247870468277) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (39963369322309446605727920754468634802188342390994147485460249179179129455647935746504565770045047321068247870468277 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (39963369322309446605727920754468634802188342390994147485460249179179129455647935746504565770045047321068247870468277 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (40348087405243326451797671688269616245151046573369434947732501034530773988034805498740693426120675093164037119120252 : Int) * 39963369322309446605727920754468634802188342390994147485460249179179129455647935746504565770045047321068247870468277 = (40348087405243326451797671688269616245151046573369434947732501034530773988034805498740693426120675093164037119120252 : Int) * 39963369322309446605727920754468634802188342390994147485460249179179129455647935746504565770045047321068247870468277 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G036082F03LogY ^ 2) * q11EdgeS005G036082F03LogH1)) = q11EdgeS005G036082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G036082F03LogY ^ 2) 0 5 q11EdgeS005G036082F03LogH1 q11EdgeS005G036082F03LogH0 q11EdgeS005G036082F03LogH1_exact hBridge32
theorem q11EdgeS005G036082F03LogP0_exact : (q11EdgeS005G036082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G036082F03LogP0 := by
  have hBridge1 : q11EdgeS005G036082F03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G036082F03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G036082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G036082F03LogP1_exact : (q11EdgeS005G036082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G036082F03LogP1 := by
  have hBridge1 : q11EdgeS005G036082F03LogP1 = N3.frac (1570907474642374274025) (55339378102533180140521) := by simp only [q11EdgeS005G036082F03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082F03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G036082F03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082F03LogY = N3.frac (-39634675155) (235243231789) := by simp only [q11EdgeS005G036082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (235243231789 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (235243231789 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (55339378102533180140521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-39634675155 : Int) * (-39634675155 : Int) * (55339378102533180140521 : Int) = (1570907474642374274025 : Int) * 235243231789 * 235243231789 := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082F03LogY * q11EdgeS005G036082F03LogY) = N3.frac (1570907474642374274025) (55339378102533180140521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082F03LogY ^ 2) = (q11EdgeS005G036082F03LogY * q11EdgeS005G036082F03LogY) := pow_two q11EdgeS005G036082F03LogY
  have hBridge10 : (q11EdgeS005G036082F03LogY ^ 2) = N3.frac (1570907474642374274025) (55339378102533180140521) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (55339378102533180140521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (55339378102533180140521 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (1570907474642374274025 : Int) * (55339378102533180140521 : Int) = (1570907474642374274025 : Int) * 1 * 55339378102533180140521 := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082F03LogP0 * (q11EdgeS005G036082F03LogY ^ 2)) = N3.frac (1570907474642374274025) (55339378102533180140521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (55339378102533180140521 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (55339378102533180140521 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1570907474642374274025 : Int) * 55339378102533180140521 = (1570907474642374274025 : Int) * 55339378102533180140521 := by decide +kernel
  have hBridge19 : (q11EdgeS005G036082F03LogP0 * (q11EdgeS005G036082F03LogY ^ 2)) = q11EdgeS005G036082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082F03LogY ^ 2) 0 q11EdgeS005G036082F03LogP0 q11EdgeS005G036082F03LogP1 q11EdgeS005G036082F03LogP0_exact hBridge19
theorem q11EdgeS005G036082F03LogP2_exact : (q11EdgeS005G036082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G036082F03LogP2 := by
  have hBridge1 : q11EdgeS005G036082F03LogP2 = N3.frac (2467750293887281772755037833629145789700625) (3062446768775128837189822501604529993306151441) := by simp only [q11EdgeS005G036082F03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082F03LogP1 = N3.frac (1570907474642374274025) (55339378102533180140521) := by simp only [q11EdgeS005G036082F03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082F03LogY = N3.frac (-39634675155) (235243231789) := by simp only [q11EdgeS005G036082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (235243231789 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (235243231789 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (55339378102533180140521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-39634675155 : Int) * (-39634675155 : Int) * (55339378102533180140521 : Int) = (1570907474642374274025 : Int) * 235243231789 * 235243231789 := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082F03LogY * q11EdgeS005G036082F03LogY) = N3.frac (1570907474642374274025) (55339378102533180140521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082F03LogY ^ 2) = (q11EdgeS005G036082F03LogY * q11EdgeS005G036082F03LogY) := pow_two q11EdgeS005G036082F03LogY
  have hBridge10 : (q11EdgeS005G036082F03LogY ^ 2) = N3.frac (1570907474642374274025) (55339378102533180140521) := hBridge9.trans hBridge8
  have hInt11 : (55339378102533180140521 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (55339378102533180140521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3062446768775128837189822501604529993306151441 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1570907474642374274025 : Int) * (1570907474642374274025 : Int) * (3062446768775128837189822501604529993306151441 : Int) = (2467750293887281772755037833629145789700625 : Int) * 55339378102533180140521 * 55339378102533180140521 := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082F03LogP1 * (q11EdgeS005G036082F03LogY ^ 2)) = N3.frac (2467750293887281772755037833629145789700625) (3062446768775128837189822501604529993306151441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3062446768775128837189822501604529993306151441 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3062446768775128837189822501604529993306151441 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2467750293887281772755037833629145789700625 : Int) * 3062446768775128837189822501604529993306151441 = (2467750293887281772755037833629145789700625 : Int) * 3062446768775128837189822501604529993306151441 := by decide +kernel
  have hBridge19 : (q11EdgeS005G036082F03LogP1 * (q11EdgeS005G036082F03LogY ^ 2)) = q11EdgeS005G036082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082F03LogY ^ 2) 1 q11EdgeS005G036082F03LogP1 q11EdgeS005G036082F03LogP2 q11EdgeS005G036082F03LogP1_exact hBridge19
theorem q11EdgeS005G036082F03LogP3_exact : (q11EdgeS005G036082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G036082F03LogP3 := by
  have hBridge1 : q11EdgeS005G036082F03LogP3 = N3.frac (3876607382218446753875681527954926117815275292711074306463765625) (169473899656127857933524792151023335867725194685772277996686086640761) := by simp only [q11EdgeS005G036082F03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082F03LogP2 = N3.frac (2467750293887281772755037833629145789700625) (3062446768775128837189822501604529993306151441) := by simp only [q11EdgeS005G036082F03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082F03LogY = N3.frac (-39634675155) (235243231789) := by simp only [q11EdgeS005G036082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (235243231789 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (235243231789 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (55339378102533180140521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-39634675155 : Int) * (-39634675155 : Int) * (55339378102533180140521 : Int) = (1570907474642374274025 : Int) * 235243231789 * 235243231789 := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082F03LogY * q11EdgeS005G036082F03LogY) = N3.frac (1570907474642374274025) (55339378102533180140521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082F03LogY ^ 2) = (q11EdgeS005G036082F03LogY * q11EdgeS005G036082F03LogY) := pow_two q11EdgeS005G036082F03LogY
  have hBridge10 : (q11EdgeS005G036082F03LogY ^ 2) = N3.frac (1570907474642374274025) (55339378102533180140521) := hBridge9.trans hBridge8
  have hInt11 : (3062446768775128837189822501604529993306151441 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (55339378102533180140521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (169473899656127857933524792151023335867725194685772277996686086640761 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2467750293887281772755037833629145789700625 : Int) * (1570907474642374274025 : Int) * (169473899656127857933524792151023335867725194685772277996686086640761 : Int) = (3876607382218446753875681527954926117815275292711074306463765625 : Int) * 3062446768775128837189822501604529993306151441 * 55339378102533180140521 := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082F03LogP2 * (q11EdgeS005G036082F03LogY ^ 2)) = N3.frac (3876607382218446753875681527954926117815275292711074306463765625) (169473899656127857933524792151023335867725194685772277996686086640761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (169473899656127857933524792151023335867725194685772277996686086640761 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (169473899656127857933524792151023335867725194685772277996686086640761 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3876607382218446753875681527954926117815275292711074306463765625 : Int) * 169473899656127857933524792151023335867725194685772277996686086640761 = (3876607382218446753875681527954926117815275292711074306463765625 : Int) * 169473899656127857933524792151023335867725194685772277996686086640761 := by decide +kernel
  have hBridge19 : (q11EdgeS005G036082F03LogP2 * (q11EdgeS005G036082F03LogY ^ 2)) = q11EdgeS005G036082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082F03LogY ^ 2) 2 q11EdgeS005G036082F03LogP2 q11EdgeS005G036082F03LogP3 q11EdgeS005G036082F03LogP2_exact hBridge19
theorem q11EdgeS005G036082F03LogP4_exact : (q11EdgeS005G036082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G036082F03LogP4 := by
  have hBridge1 : q11EdgeS005G036082F03LogP4 = N3.frac (6089791512980765559166877006592142150215968916541463435804091662189273058327125390625) (9378580211581227429071964959308181743165302747419417070699638597237483388063068530826376481) := by simp only [q11EdgeS005G036082F03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082F03LogP3 = N3.frac (3876607382218446753875681527954926117815275292711074306463765625) (169473899656127857933524792151023335867725194685772277996686086640761) := by simp only [q11EdgeS005G036082F03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082F03LogY = N3.frac (-39634675155) (235243231789) := by simp only [q11EdgeS005G036082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (235243231789 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (235243231789 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (55339378102533180140521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-39634675155 : Int) * (-39634675155 : Int) * (55339378102533180140521 : Int) = (1570907474642374274025 : Int) * 235243231789 * 235243231789 := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082F03LogY * q11EdgeS005G036082F03LogY) = N3.frac (1570907474642374274025) (55339378102533180140521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082F03LogY ^ 2) = (q11EdgeS005G036082F03LogY * q11EdgeS005G036082F03LogY) := pow_two q11EdgeS005G036082F03LogY
  have hBridge10 : (q11EdgeS005G036082F03LogY ^ 2) = N3.frac (1570907474642374274025) (55339378102533180140521) := hBridge9.trans hBridge8
  have hInt11 : (169473899656127857933524792151023335867725194685772277996686086640761 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (55339378102533180140521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (9378580211581227429071964959308181743165302747419417070699638597237483388063068530826376481 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3876607382218446753875681527954926117815275292711074306463765625 : Int) * (1570907474642374274025 : Int) * (9378580211581227429071964959308181743165302747419417070699638597237483388063068530826376481 : Int) = (6089791512980765559166877006592142150215968916541463435804091662189273058327125390625 : Int) * 169473899656127857933524792151023335867725194685772277996686086640761 * 55339378102533180140521 := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082F03LogP3 * (q11EdgeS005G036082F03LogY ^ 2)) = N3.frac (6089791512980765559166877006592142150215968916541463435804091662189273058327125390625) (9378580211581227429071964959308181743165302747419417070699638597237483388063068530826376481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9378580211581227429071964959308181743165302747419417070699638597237483388063068530826376481 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (9378580211581227429071964959308181743165302747419417070699638597237483388063068530826376481 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6089791512980765559166877006592142150215968916541463435804091662189273058327125390625 : Int) * 9378580211581227429071964959308181743165302747419417070699638597237483388063068530826376481 = (6089791512980765559166877006592142150215968916541463435804091662189273058327125390625 : Int) * 9378580211581227429071964959308181743165302747419417070699638597237483388063068530826376481 := by decide +kernel
  have hBridge19 : (q11EdgeS005G036082F03LogP3 * (q11EdgeS005G036082F03LogY ^ 2)) = q11EdgeS005G036082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082F03LogY ^ 2) 3 q11EdgeS005G036082F03LogP3 q11EdgeS005G036082F03LogP4 q11EdgeS005G036082F03LogP3_exact hBridge19
theorem q11EdgeS005G036082F03LogP5_exact : (q11EdgeS005G036082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G036082F03LogP5 := by
  have hBridge1 : q11EdgeS005G036082F03LogP5 = N3.frac (9566499006755178037251661942752889174380788738161252671927655180299947823576309036053360685017878916015625) (519004796393629176697765204603488763664783667415508408902081158171157525398025139564994360649935679494392829486601) := by simp only [q11EdgeS005G036082F03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082F03LogP4 = N3.frac (6089791512980765559166877006592142150215968916541463435804091662189273058327125390625) (9378580211581227429071964959308181743165302747419417070699638597237483388063068530826376481) := by simp only [q11EdgeS005G036082F03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082F03LogY = N3.frac (-39634675155) (235243231789) := by simp only [q11EdgeS005G036082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (235243231789 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (235243231789 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (55339378102533180140521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-39634675155 : Int) * (-39634675155 : Int) * (55339378102533180140521 : Int) = (1570907474642374274025 : Int) * 235243231789 * 235243231789 := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082F03LogY * q11EdgeS005G036082F03LogY) = N3.frac (1570907474642374274025) (55339378102533180140521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082F03LogY ^ 2) = (q11EdgeS005G036082F03LogY * q11EdgeS005G036082F03LogY) := pow_two q11EdgeS005G036082F03LogY
  have hBridge10 : (q11EdgeS005G036082F03LogY ^ 2) = N3.frac (1570907474642374274025) (55339378102533180140521) := hBridge9.trans hBridge8
  have hInt11 : (9378580211581227429071964959308181743165302747419417070699638597237483388063068530826376481 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (55339378102533180140521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (519004796393629176697765204603488763664783667415508408902081158171157525398025139564994360649935679494392829486601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6089791512980765559166877006592142150215968916541463435804091662189273058327125390625 : Int) * (1570907474642374274025 : Int) * (519004796393629176697765204603488763664783667415508408902081158171157525398025139564994360649935679494392829486601 : Int) = (9566499006755178037251661942752889174380788738161252671927655180299947823576309036053360685017878916015625 : Int) * 9378580211581227429071964959308181743165302747419417070699638597237483388063068530826376481 * 55339378102533180140521 := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082F03LogP4 * (q11EdgeS005G036082F03LogY ^ 2)) = N3.frac (9566499006755178037251661942752889174380788738161252671927655180299947823576309036053360685017878916015625) (519004796393629176697765204603488763664783667415508408902081158171157525398025139564994360649935679494392829486601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (519004796393629176697765204603488763664783667415508408902081158171157525398025139564994360649935679494392829486601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (519004796393629176697765204603488763664783667415508408902081158171157525398025139564994360649935679494392829486601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (9566499006755178037251661942752889174380788738161252671927655180299947823576309036053360685017878916015625 : Int) * 519004796393629176697765204603488763664783667415508408902081158171157525398025139564994360649935679494392829486601 = (9566499006755178037251661942752889174380788738161252671927655180299947823576309036053360685017878916015625 : Int) * 519004796393629176697765204603488763664783667415508408902081158171157525398025139564994360649935679494392829486601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G036082F03LogP4 * (q11EdgeS005G036082F03LogY ^ 2)) = q11EdgeS005G036082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082F03LogY ^ 2) 4 q11EdgeS005G036082F03LogP4 q11EdgeS005G036082F03LogP5 q11EdgeS005G036082F03LogP4_exact hBridge19
theorem q11EdgeS005G036082F03LogP6_exact : (q11EdgeS005G036082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G036082F03LogP6 := by
  have hBridge1 : q11EdgeS005G036082F03LogP6 = N3.frac (15028084795870558521344527227381034485829078644156681634116854008542124591631766738985170059136170933995800276102141054931640625) (28721402664655294083528824634432735671291135008238670893524358409076821888247025439249488397873695359544398238359059268868542713466659121) := by simp only [q11EdgeS005G036082F03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082F03LogP5 = N3.frac (9566499006755178037251661942752889174380788738161252671927655180299947823576309036053360685017878916015625) (519004796393629176697765204603488763664783667415508408902081158171157525398025139564994360649935679494392829486601) := by simp only [q11EdgeS005G036082F03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082F03LogY = N3.frac (-39634675155) (235243231789) := by simp only [q11EdgeS005G036082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (235243231789 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (235243231789 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (55339378102533180140521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-39634675155 : Int) * (-39634675155 : Int) * (55339378102533180140521 : Int) = (1570907474642374274025 : Int) * 235243231789 * 235243231789 := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082F03LogY * q11EdgeS005G036082F03LogY) = N3.frac (1570907474642374274025) (55339378102533180140521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082F03LogY ^ 2) = (q11EdgeS005G036082F03LogY * q11EdgeS005G036082F03LogY) := pow_two q11EdgeS005G036082F03LogY
  have hBridge10 : (q11EdgeS005G036082F03LogY ^ 2) = N3.frac (1570907474642374274025) (55339378102533180140521) := hBridge9.trans hBridge8
  have hInt11 : (519004796393629176697765204603488763664783667415508408902081158171157525398025139564994360649935679494392829486601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (55339378102533180140521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (28721402664655294083528824634432735671291135008238670893524358409076821888247025439249488397873695359544398238359059268868542713466659121 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9566499006755178037251661942752889174380788738161252671927655180299947823576309036053360685017878916015625 : Int) * (1570907474642374274025 : Int) * (28721402664655294083528824634432735671291135008238670893524358409076821888247025439249488397873695359544398238359059268868542713466659121 : Int) = (15028084795870558521344527227381034485829078644156681634116854008542124591631766738985170059136170933995800276102141054931640625 : Int) * 519004796393629176697765204603488763664783667415508408902081158171157525398025139564994360649935679494392829486601 * 55339378102533180140521 := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082F03LogP5 * (q11EdgeS005G036082F03LogY ^ 2)) = N3.frac (15028084795870558521344527227381034485829078644156681634116854008542124591631766738985170059136170933995800276102141054931640625) (28721402664655294083528824634432735671291135008238670893524358409076821888247025439249488397873695359544398238359059268868542713466659121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (28721402664655294083528824634432735671291135008238670893524358409076821888247025439249488397873695359544398238359059268868542713466659121 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (28721402664655294083528824634432735671291135008238670893524358409076821888247025439249488397873695359544398238359059268868542713466659121 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (15028084795870558521344527227381034485829078644156681634116854008542124591631766738985170059136170933995800276102141054931640625 : Int) * 28721402664655294083528824634432735671291135008238670893524358409076821888247025439249488397873695359544398238359059268868542713466659121 = (15028084795870558521344527227381034485829078644156681634116854008542124591631766738985170059136170933995800276102141054931640625 : Int) * 28721402664655294083528824634432735671291135008238670893524358409076821888247025439249488397873695359544398238359059268868542713466659121 := by decide +kernel
  have hBridge19 : (q11EdgeS005G036082F03LogP5 * (q11EdgeS005G036082F03LogY ^ 2)) = q11EdgeS005G036082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082F03LogY ^ 2) 5 q11EdgeS005G036082F03LogP5 q11EdgeS005G036082F03LogP6 q11EdgeS005G036082F03LogP5_exact hBridge19
def q11EdgeS005G036082F03LogPositive : QI := ⟨((1337213507245 : Rat) / 549755813888), ((2674427014891 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G036082F03LogPositive_exact : logPos q11EdgeS005G036082F03LogArgument q11EdgeS005G036082F03LogK = q11EdgeS005G036082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G036082F03LogArgument q11EdgeS005G036082F03LogK q11EdgeS005G036082F03LogDown q11EdgeS005G036082F03LogUp q11EdgeS005G036082F03LogY q11EdgeS005G036082F03LogH0 q11EdgeS005G036082F03LogP6 q11EdgeS005G036082F03LogPositive
    q11EdgeS005G036082F03LogDown_exact q11EdgeS005G036082F03LogUp_exact q11EdgeS005G036082F03LogY_exact q11EdgeS005G036082F03LogH0_exact q11EdgeS005G036082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082F03LogDown = N3.frac (97804278317) (137438953472) := by simp only [q11EdgeS005G036082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G036082F03LogUp = N3.frac (782434226537) (1099511627776) := by simp only [q11EdgeS005G036082F03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G036082F03LogY = N3.frac (-39634675155) (235243231789) := by simp only [q11EdgeS005G036082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G036082F03LogH0 = N3.frac (40348087405243326451797671688269616245151046573369434947732501034530773988034805498740693426120675093164037119120252) (39963369322309446605727920754468634802188342390994147485460249179179129455647935746504565770045047321068247870468277) := by simp only [q11EdgeS005G036082F03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G036082F03LogP6 = N3.frac (15028084795870558521344527227381034485829078644156681634116854008542124591631766738985170059136170933995800276102141054931640625) (28721402664655294083528824634432735671291135008238670893524358409076821888247025439249488397873695359544398238359059268868542713466659121) := by simp only [q11EdgeS005G036082F03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (137438953472 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 137438953472 < (97804278317 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G036082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (235243231789 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-39634675155 : Int) * 1 < (0 : Int) * 235243231789 := by decide +kernel
  have hBridge16 : q11EdgeS005G036082F03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G036082F03LogY) = N3.frac (39634675155) (235243231789) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-39634675155) (235243231789))
  have hInt18 : (235243231789 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (39963369322309446605727920754468634802188342390994147485460249179179129455647935746504565770045047321068247870468277 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (9401112152557452996655572557112488814301584393518330703064576905003332943286224743994352311989502339921531336880674534282457553 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-39634675155 : Int) * (40348087405243326451797671688269616245151046573369434947732501034530773988034805498740693426120675093164037119120252 : Int) * (9401112152557452996655572557112488814301584393518330703064576905003332943286224743994352311989502339921531336880674534282457553 : Int) = (-1599183337432366087648619483149906663933072574843773427959282082339328664866483372776195145523736949146855972344693227401739060 : Int) * 235243231789 * 39963369322309446605727920754468634802188342390994147485460249179179129455647935746504565770045047321068247870468277 := by decide +kernel
  have hBridge22 : (q11EdgeS005G036082F03LogY * q11EdgeS005G036082F03LogH0) = N3.frac (-1599183337432366087648619483149906663933072574843773427959282082339328664866483372776195145523736949146855972344693227401739060) (9401112152557452996655572557112488814301584393518330703064576905003332943286224743994352311989502339921531336880674534282457553) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (9401112152557452996655572557112488814301584393518330703064576905003332943286224743994352311989502339921531336880674534282457553 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9401112152557452996655572557112488814301584393518330703064576905003332943286224743994352311989502339921531336880674534282457553 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-1599183337432366087648619483149906663933072574843773427959282082339328664866483372776195145523736949146855972344693227401739060 : Int) * (9401112152557452996655572557112488814301584393518330703064576905003332943286224743994352311989502339921531336880674534282457553 : Int) = (-3198366674864732175297238966299813327866145149687546855918564164678657329732966745552390291047473898293711944689386454803478120 : Int) * 1 * 9401112152557452996655572557112488814301584393518330703064576905003332943286224743994352311989502339921531336880674534282457553 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G036082F03LogY * q11EdgeS005G036082F03LogH0)) = N3.frac (-3198366674864732175297238966299813327866145149687546855918564164678657329732966745552390291047473898293711944689386454803478120) (9401112152557452996655572557112488814301584393518330703064576905003332943286224743994352311989502339921531336880674534282457553) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (235243231789 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (28721402664655294083528824634432735671291135008238670893524358409076821888247025439249488397873695359544398238359059268868542713466659121 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6756515584346707583877531620540593228050908985643982081638638384343970092964363660295146937380667972211276568222823450594431465314684303324853997469 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (39634675155 : Int) * (15028084795870558521344527227381034485829078644156681634116854008542124591631766738985170059136170933995800276102141054931640625 : Int) * (6756515584346707583877531620540593228050908985643982081638638384343970092964363660295146937380667972211276568222823450594431465314684303324853997469 : Int) = (595633259086124072421907470494300123253687982914097915490976073939126703322862106078410889656294274879476490077567670312204586903076171875 : Int) * 235243231789 * 28721402664655294083528824634432735671291135008238670893524358409076821888247025439249488397873695359544398238359059268868542713466659121 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G036082F03LogY) * q11EdgeS005G036082F03LogP6) = N3.frac (595633259086124072421907470494300123253687982914097915490976073939126703322862106078410889656294274879476490077567670312204586903076171875) (6756515584346707583877531620540593228050908985643982081638638384343970092964363660295146937380667972211276568222823450594431465314684303324853997469) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (235243231789 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (235243231789 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (55339378102533180140521 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-39634675155 : Int) * (-39634675155 : Int) * (55339378102533180140521 : Int) = (1570907474642374274025 : Int) * 235243231789 * 235243231789 := by decide +kernel
  have hBridge37 : (q11EdgeS005G036082F03LogY * q11EdgeS005G036082F03LogY) = N3.frac (1570907474642374274025) (55339378102533180140521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G036082F03LogY ^ 2) = (q11EdgeS005G036082F03LogY * q11EdgeS005G036082F03LogY) := pow_two q11EdgeS005G036082F03LogY
  have hBridge39 : (q11EdgeS005G036082F03LogY ^ 2) = N3.frac (1570907474642374274025) (55339378102533180140521) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (55339378102533180140521 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (55339378102533180140521 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 55339378102533180140521 - (1570907474642374274025 : Int) * 1) * (55339378102533180140521 : Int) = (53768470627890805866496 : Int) * 1 * 55339378102533180140521 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G036082F03LogY ^ 2)) = N3.frac (53768470627890805866496) (55339378102533180140521) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6756515584346707583877531620540593228050908985643982081638638384343970092964363660295146937380667972211276568222823450594431465314684303324853997469 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (55339378102533180140521 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (6564719774601204158931081817299723296733069961408039014500438044530612961177817608850558368830020536101697879655820905918317272988613527131331231744 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (53768470627890805866496 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (595633259086124072421907470494300123253687982914097915490976073939126703322862106078410889656294274879476490077567670312204586903076171875 : Int) * 55339378102533180140521 * (6564719774601204158931081817299723296733069961408039014500438044530612961177817608850558368830020536101697879655820905918317272988613527131331231744 : Int) = (595633259086124072421907470494300123253687982914097915490976073939126703322862106078410889656294274879476490077567670312204586903076171875 : Int) * 6756515584346707583877531620540593228050908985643982081638638384343970092964363660295146937380667972211276568222823450594431465314684303324853997469 * (53768470627890805866496 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G036082F03LogY) * q11EdgeS005G036082F03LogP6) / ((1 : Rat) - (q11EdgeS005G036082F03LogY ^ 2))) = N3.frac (595633259086124072421907470494300123253687982914097915490976073939126703322862106078410889656294274879476490077567670312204586903076171875) (6564719774601204158931081817299723296733069961408039014500438044530612961177817608850558368830020536101697879655820905918317272988613527131331231744) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (6564719774601204158931081817299723296733069961408039014500438044530612961177817608850558368830020536101697879655820905918317272988613527131331231744 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (3282359887300602079465540908649861648366534980704019507250219022265306480588908804425279184415010268050848939827910452959158636494306763565665615872 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (595633259086124072421907470494300123253687982914097915490976073939126703322862106078410889656294274879476490077567670312204586903076171875 : Int) * (3282359887300602079465540908649861648366534980704019507250219022265306480588908804425279184415010268050848939827910452959158636494306763565665615872 : Int) = (595633259086124072421907470494300123253687982914097915490976073939126703322862106078410889656294274879476490077567670312204586903076171875 : Int) * 1 * 6564719774601204158931081817299723296733069961408039014500438044530612961177817608850558368830020536101697879655820905918317272988613527131331231744 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G036082F03LogY) * q11EdgeS005G036082F03LogP6) / ((1 : Rat) - (q11EdgeS005G036082F03LogY ^ 2)))) = N3.frac (595633259086124072421907470494300123253687982914097915490976073939126703322862106078410889656294274879476490077567670312204586903076171875) (3282359887300602079465540908649861648366534980704019507250219022265306480588908804425279184415010268050848939827910452959158636494306763565665615872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS005G036082F03LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS005G036082F03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G036082F03LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G036082F03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((782434226537 : Int) * 137438953472 - (97804278317 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := by decide +kernel
  have hBridge71 : (q11EdgeS005G036082F03LogUp - q11EdgeS005G036082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (782434226536 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (97804278317 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 137438953472 * (782434226536 : Int) = (1 : Int) * 1099511627776 * (97804278317 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G036082F03LogUp - q11EdgeS005G036082F03LogDown) / q11EdgeS005G036082F03LogDown) = N3.frac (1) (782434226536) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (9401112152557452996655572557112488814301584393518330703064576905003332943286224743994352311989502339921531336880674534282457553 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (3282359887300602079465540908649861648366534980704019507250219022265306480588908804425279184415010268050848939827910452959158636494306763565665615872 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (252741711322146360118846649966039346924223193514209502058266864714428599005345977940746497199955790639915368366749104877855215010061620794556252422144 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-3198366674864732175297238966299813327866145149687546855918564164678657329732966745552390291047473898293711944689386454803478120 : Int) * 3282359887300602079465540908649861648366534980704019507250219022265306480588908804425279184415010268050848939827910452959158636494306763565665615872 - (595633259086124072421907470494300123253687982914097915490976073939126703322862106078410889656294274879476490077567670312204586903076171875 : Int) * 9401112152557452996655572557112488814301584393518330703064576905003332943286224743994352311989502339921531336880674534282457553) * (252741711322146360118846649966039346924223193514209502058266864714428599005345977940746497199955790639915368366749104877855215010061620794556252422144 : Int) = (-85985642353208328431064661777835867087403622802107090745842660089398314965449767151766440807984954278702238532855588375247575853591252745577453768135 : Int) * 9401112152557452996655572557112488814301584393518330703064576905003332943286224743994352311989502339921531336880674534282457553 * 3282359887300602079465540908649861648366534980704019507250219022265306480588908804425279184415010268050848939827910452959158636494306763565665615872 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G036082F03LogY * q11EdgeS005G036082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G036082F03LogY) * q11EdgeS005G036082F03LogP6) / ((1 : Rat) - (q11EdgeS005G036082F03LogY ^ 2))))) = N3.frac (-85985642353208328431064661777835867087403622802107090745842660089398314965449767151766440807984954278702238532855588375247575853591252745577453768135) (252741711322146360118846649966039346924223193514209502058266864714428599005345977940746497199955790639915368366749104877855215010061620794556252422144) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G036082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (252741711322146360118846649966039346924223193514209502058266864714428599005345977940746497199955790639915368366749104877855215010061620794556252422144 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (120516639386246852931426358206767724477874371296982527760632927281584071638749112100957153892496009178121265586256554068496329789191065213468672000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-85985642353208328431064661777835867087403622802107090745842660089398314965449767151766440807984954278702238532855588375247575853591252745577453768135 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 252741711322146360118846649966039346924223193514209502058266864714428599005345977940746497199955790639915368366749104877855215010061620794556252422144) * (120516639386246852931426358206767724477874371296982527760632927281584071638749112100957153892496009178121265586256554068496329789191065213468672000000000000000000000 : Int) = (293141925858572530183292752481949231388328302821965402487016897503043838302274949951994521107099090010910687823195903950902088612286554820475920295310698138521915021 : Int) * 252741711322146360118846649966039346924223193514209502058266864714428599005345977940746497199955790639915368366749104877855215010061620794556252422144 * 250000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G036082F03LogY * q11EdgeS005G036082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G036082F03LogY) * q11EdgeS005G036082F03LogP6) / ((1 : Rat) - (q11EdgeS005G036082F03LogY ^ 2))))) + ((q11EdgeS005G036082F03LogK : Rat) * L2.lo)) = N3.frac (293141925858572530183292752481949231388328302821965402487016897503043838302274949951994521107099090010910687823195903950902088612286554820475920295310698138521915021) (120516639386246852931426358206767724477874371296982527760632927281584071638749112100957153892496009178121265586256554068496329789191065213468672000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (9401112152557452996655572557112488814301584393518330703064576905003332943286224743994352311989502339921531336880674534282457553 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (3282359887300602079465540908649861648366534980704019507250219022265306480588908804425279184415010268050848939827910452959158636494306763565665615872 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (252741711322146360118846649966039346924223193514209502058266864714428599005345977940746497199955790639915368366749104877855215010061620794556252422144 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-3198366674864732175297238966299813327866145149687546855918564164678657329732966745552390291047473898293711944689386454803478120 : Int) * 3282359887300602079465540908649861648366534980704019507250219022265306480588908804425279184415010268050848939827910452959158636494306763565665615872 + (595633259086124072421907470494300123253687982914097915490976073939126703322862106078410889656294274879476490077567670312204586903076171875 : Int) * 9401112152557452996655572557112488814301584393518330703064576905003332943286224743994352311989502339921531336880674534282457553) * (252741711322146360118846649966039346924223193514209502058266864714428599005345977940746497199955790639915368366749104877855215010061620794556252422144 : Int) = (-85985642261480806531801554624862116631281403821039141377071581103787999578824254840045676471909677271632920201416208903302154625511746362503723299385 : Int) * 9401112152557452996655572557112488814301584393518330703064576905003332943286224743994352311989502339921531336880674534282457553 * 3282359887300602079465540908649861648366534980704019507250219022265306480588908804425279184415010268050848939827910452959158636494306763565665615872 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G036082F03LogY * q11EdgeS005G036082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G036082F03LogY) * q11EdgeS005G036082F03LogP6) / ((1 : Rat) - (q11EdgeS005G036082F03LogY ^ 2))))) = N3.frac (-85985642261480806531801554624862116631281403821039141377071581103787999578824254840045676471909677271632920201416208903302154625511746362503723299385) (252741711322146360118846649966039346924223193514209502058266864714428599005345977940746497199955790639915368366749104877855215010061620794556252422144) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (252741711322146360118846649966039346924223193514209502058266864714428599005345977940746497199955790639915368366749104877855215010061620794556252422144 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (782434226536 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (252741711322146360118846649966039346924223193514209502058266864714428599005345977940746497199955790639915368366749104877855215010061620794556252422144 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-85985642261480806531801554624862116631281403821039141377071581103787999578824254840045676471909677271632920201416208903302154625511746362503723299385 : Int) * 782434226536 + (1 : Int) * 252741711322146360118846649966039346924223193514209502058266864714428599005345977940746497199955790639915368366749104877855215010061620794556252422144) * (252741711322146360118846649966039346924223193514209502058266864714428599005345977940746497199955790639915368366749104877855215010061620794556252422144 : Int) = (-85985642261157786777871455237808573579209777967834412400662419305818599220559725129946366407567583546923344991453981284917021379278440874370577805881 : Int) * 252741711322146360118846649966039346924223193514209502058266864714428599005345977940746497199955790639915368366749104877855215010061620794556252422144 * 782434226536 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G036082F03LogY * q11EdgeS005G036082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G036082F03LogY) * q11EdgeS005G036082F03LogP6) / ((1 : Rat) - (q11EdgeS005G036082F03LogY ^ 2))))) + ((q11EdgeS005G036082F03LogUp - q11EdgeS005G036082F03LogDown) / q11EdgeS005G036082F03LogDown)) = N3.frac (-85985642261157786777871455237808573579209777967834412400662419305818599220559725129946366407567583546923344991453981284917021379278440874370577805881) (252741711322146360118846649966039346924223193514209502058266864714428599005345977940746497199955790639915368366749104877855215010061620794556252422144) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G036082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (252741711322146360118846649966039346924223193514209502058266864714428599005345977940746497199955790639915368366749104877855215010061620794556252422144 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (120516639386246852931426358206767724477874371296982527760632927281584071638749112100957153892496009178121265586256554068496329789191065213468672000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-85985642261157786777871455237808573579209777967834412400662419305818599220559725129946366407567583546923344991453981284917021379278440874370577805881 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 252741711322146360118846649966039346924223193514209502058266864714428599005345977940746497199955790639915368366749104877855215010061620794556252422144) * (120516639386246852931426358206767724477874371296982527760632927281584071638749112100957153892496009178121265586256554068496329789191065213468672000000000000000000000 : Int) = (293141925902465648876741855544252716757376054932511913056053921790094349544723332081986905443779862145473122749324973399797645990950480129999644289706071713340633459 : Int) * 252741711322146360118846649966039346924223193514209502058266864714428599005345977940746497199955790639915368366749104877855215010061620794556252422144 * 125000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G036082F03LogY * q11EdgeS005G036082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G036082F03LogY) * q11EdgeS005G036082F03LogP6) / ((1 : Rat) - (q11EdgeS005G036082F03LogY ^ 2))))) + ((q11EdgeS005G036082F03LogUp - q11EdgeS005G036082F03LogDown) / q11EdgeS005G036082F03LogDown)) + ((q11EdgeS005G036082F03LogK : Rat) * L2.hi)) = N3.frac (293141925902465648876741855544252716757376054932511913056053921790094349544723332081986905443779862145473122749324973399797645990950480129999644289706071713340633459) (120516639386246852931426358206767724477874371296982527760632927281584071638749112100957153892496009178121265586256554068496329789191065213468672000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (120516639386246852931426358206767724477874371296982527760632927281584071638749112100957153892496009178121265586256554068496329789191065213468672000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (2674427014490 : Int) * 120516639386246852931426358206767724477874371296982527760632927281584071638749112100957153892496009178121265586256554068496329789191065213468672000000000000000000000 ≤ (293141925858572530183292752481949231388328302821965402487016897503043838302274949951994521107099090010910687823195903950902088612286554820475920295310698138521915021 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (293141925858572530183292752481949231388328302821965402487016897503043838302274949951994521107099090010910687823195903950902088612286554820475920295310698138521915021 : Int) * 1099511627776 < ((2674427014490 : Int)+1) * 120516639386246852931426358206767724477874371296982527760632927281584071638749112100957153892496009178121265586256554068496329789191065213468672000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G036082F03LogY * q11EdgeS005G036082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G036082F03LogY) * q11EdgeS005G036082F03LogP6) / ((1 : Rat) - (q11EdgeS005G036082F03LogY ^ 2))))) + ((q11EdgeS005G036082F03LogK : Rat) * L2.lo))) = N3.frac (2674427014490) 1099511627776 := root129_rdn_cert (2674427014490 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (120516639386246852931426358206767724477874371296982527760632927281584071638749112100957153892496009178121265586256554068496329789191065213468672000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((2674427014891 : Int)-1) * 120516639386246852931426358206767724477874371296982527760632927281584071638749112100957153892496009178121265586256554068496329789191065213468672000000000000000000000 < (293141925902465648876741855544252716757376054932511913056053921790094349544723332081986905443779862145473122749324973399797645990950480129999644289706071713340633459 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (293141925902465648876741855544252716757376054932511913056053921790094349544723332081986905443779862145473122749324973399797645990950480129999644289706071713340633459 : Int) * 1099511627776 ≤ (2674427014891 : Int) * 120516639386246852931426358206767724477874371296982527760632927281584071638749112100957153892496009178121265586256554068496329789191065213468672000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G036082F03LogY * q11EdgeS005G036082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G036082F03LogY) * q11EdgeS005G036082F03LogP6) / ((1 : Rat) - (q11EdgeS005G036082F03LogY ^ 2))))) + ((q11EdgeS005G036082F03LogUp - q11EdgeS005G036082F03LogDown) / q11EdgeS005G036082F03LogDown)) + ((q11EdgeS005G036082F03LogK : Rat) * L2.hi))) = N3.frac (2674427014891) 1099511627776 := root129_rup_cert (2674427014891 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G036082F03LogPositive.lo = N3.frac (1337213507245) (549755813888) := by simp only [q11EdgeS005G036082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G036082F03LogPositive.hi = N3.frac (2674427014891) (1099511627776) := by simp only [q11EdgeS005G036082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (2674427014490 : Int) * 549755813888 = (1337213507245 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G036082F03LogY * q11EdgeS005G036082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G036082F03LogY) * q11EdgeS005G036082F03LogP6) / ((1 : Rat) - (q11EdgeS005G036082F03LogY ^ 2))))) + ((q11EdgeS005G036082F03LogK : Rat) * L2.lo))) = q11EdgeS005G036082F03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (2674427014891 : Int) * 1099511627776 = (2674427014891 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G036082F03LogY * q11EdgeS005G036082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G036082F03LogY) * q11EdgeS005G036082F03LogP6) / ((1 : Rat) - (q11EdgeS005G036082F03LogY ^ 2))))) + ((q11EdgeS005G036082F03LogUp - q11EdgeS005G036082F03LogDown) / q11EdgeS005G036082F03LogDown)) + ((q11EdgeS005G036082F03LogK : Rat) * L2.hi))) = q11EdgeS005G036082F03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G036082F03LogValue : QI := ⟨((1337213507245 : Rat) / 549755813888), ((2674427014891 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G036082F03LogValue_exact : logI q11EdgeS005G036082F03LogArgument = q11EdgeS005G036082F03LogValue := by
  refine q11LogI082_exact q11EdgeS005G036082F03LogArgument q11EdgeS005G036082F03LogK q11EdgeS005G036082F03LogPositive q11EdgeS005G036082F03LogValue q11EdgeS005G036082F03LogK_exact q11EdgeS005G036082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082F03LogArgument = N3.frac (5253070997143865164739979986050454299651874066041) (461365668752683275891641698903748484426025000000) := by simp only [q11EdgeS005G036082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (461365668752683275891641698903748484426025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 461365668752683275891641698903748484426025000000 < (5253070997143865164739979986050454299651874066041 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G036082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G036082F03LogPositive.lo = N3.frac (1337213507245) (549755813888) := by simp only [q11EdgeS005G036082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G036082F03LogPositive.hi = N3.frac (2674427014891) (1099511627776) := by simp only [q11EdgeS005G036082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G036082F03LogValue.lo = N3.frac (1337213507245) (549755813888) := by simp only [q11EdgeS005G036082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G036082F03LogValue.hi = N3.frac (2674427014891) (1099511627776) := by simp only [q11EdgeS005G036082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1337213507245 : Int) * 549755813888 = (1337213507245 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G036082F03LogPositive.lo = q11EdgeS005G036082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2674427014891 : Int) * 1099511627776 = (2674427014891 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G036082F03LogPositive.hi = q11EdgeS005G036082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G036082F03AtanMagnitude : Rat := ((99482518460181485914323 : Rat) / 5780955085150000000000)
def q11EdgeS005G036082F03AtanReduced : Rat := ((5780955085150000000000 : Rat) / 99482518460181485914323)
def q11EdgeS005G036082F03AtanRatio : Rat := ((5780955085150000000000 : Rat) / 99482518460181485914323)
def q11EdgeS005G036082F03AtanDown : Rat := ((31946453679 : Rat) / 549755813888)
def q11EdgeS005G036082F03AtanUp : Rat := ((63892907359 : Rat) / 1099511627776)
def q11EdgeS005G036082F03AtanIndex : Nat := 0
theorem q11EdgeS005G036082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G036082F03AtanArgument = q11EdgeS005G036082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS005G036082F03AtanArgument = N3.frac (99482518460181485914323) (5780955085150000000000) := by simp only [q11EdgeS005G036082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (5780955085150000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 5780955085150000000000 ≤ (99482518460181485914323 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G036082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G036082F03AtanMagnitude = N3.frac (99482518460181485914323) (5780955085150000000000) := by simp only [q11EdgeS005G036082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (5780955085150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (5780955085150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (99482518460181485914323 : Int) * 5780955085150000000000 = (99482518460181485914323 : Int) * 5780955085150000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G036082F03AtanArgument = q11EdgeS005G036082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G036082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS005G036082F03AtanMagnitude = q11EdgeS005G036082F03AtanReduced := by
  have hBridge1 : q11EdgeS005G036082F03AtanMagnitude = N3.frac (99482518460181485914323) (5780955085150000000000) := by simp only [q11EdgeS005G036082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (5780955085150000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 5780955085150000000000 < (99482518460181485914323 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G036082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (5780955085150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (99482518460181485914323 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (99482518460181485914323 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 5780955085150000000000 * (99482518460181485914323 : Int) = (5780955085150000000000 : Int) * 1 * (99482518460181485914323 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G036082F03AtanMagnitude) = N3.frac (5780955085150000000000) (99482518460181485914323) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G036082F03AtanReduced = N3.frac (5780955085150000000000) (99482518460181485914323) := by simp only [q11EdgeS005G036082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (99482518460181485914323 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (99482518460181485914323 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5780955085150000000000 : Int) * 99482518460181485914323 = (5780955085150000000000 : Int) * 99482518460181485914323 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G036082F03AtanMagnitude) = q11EdgeS005G036082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G036082F03AtanIndex_exact : atIdx q11EdgeS005G036082F03AtanReduced = q11EdgeS005G036082F03AtanIndex := by
  have hBridge1 : q11EdgeS005G036082F03AtanReduced = N3.frac (5780955085150000000000) (99482518460181485914323) := by simp only [q11EdgeS005G036082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (99482518460181485914323 : Int) := by decide +kernel
  have hInt11 : 0 < (8 : Int) := by decide +kernel
  have hInt12 : (5780955085150000000000 : Int) * 8 < (1 : Int) * 99482518460181485914323 := by decide +kernel
  have hBridge13 : q11EdgeS005G036082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS005G036082F03AtanIndex]
theorem q11EdgeS005G036082F03AtanRatio_exact : (q11EdgeS005G036082F03AtanReduced - (q11EdgeS005G036082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS005G036082F03AtanReduced * ((q11EdgeS005G036082F03AtanIndex : Rat) / 4)) = q11EdgeS005G036082F03AtanRatio := by
  have hBridge1 : q11EdgeS005G036082F03AtanReduced = N3.frac (5780955085150000000000) (99482518460181485914323) := by simp only [q11EdgeS005G036082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS005G036082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G036082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS005G036082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G036082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (99482518460181485914323 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (99482518460181485914323 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((5780955085150000000000 : Int) * 1 - (0 : Int) * 99482518460181485914323) * (99482518460181485914323 : Int) = (5780955085150000000000 : Int) * 99482518460181485914323 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeS005G036082F03AtanReduced - ((q11EdgeS005G036082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (5780955085150000000000) (99482518460181485914323) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (99482518460181485914323 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5780955085150000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 99482518460181485914323 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeS005G036082F03AtanReduced * ((q11EdgeS005G036082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G036082F03AtanReduced * ((q11EdgeS005G036082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (99482518460181485914323 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (99482518460181485914323 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5780955085150000000000 : Int) * 1 * (99482518460181485914323 : Int) = (5780955085150000000000 : Int) * 99482518460181485914323 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G036082F03AtanReduced - ((q11EdgeS005G036082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G036082F03AtanReduced * ((q11EdgeS005G036082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (5780955085150000000000) (99482518460181485914323) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G036082F03AtanRatio = N3.frac (5780955085150000000000) (99482518460181485914323) := by simp only [q11EdgeS005G036082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (99482518460181485914323 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (99482518460181485914323 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (5780955085150000000000 : Int) * 99482518460181485914323 = (5780955085150000000000 : Int) * 99482518460181485914323 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G036082F03AtanReduced - ((q11EdgeS005G036082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G036082F03AtanReduced * ((q11EdgeS005G036082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G036082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G036082F03AtanDown_exact : rdn q11EdgeS005G036082F03AtanRatio = q11EdgeS005G036082F03AtanDown := by
  have hBridge1 : q11EdgeS005G036082F03AtanRatio = N3.frac (5780955085150000000000) (99482518460181485914323) := by simp only [q11EdgeS005G036082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (99482518460181485914323 : Nat) := by decide +kernel
  have hInt3 : (63892907358 : Int) * 99482518460181485914323 ≤ (5780955085150000000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (5780955085150000000000 : Int) * 1099511627776 < ((63892907358 : Int)+1) * 99482518460181485914323 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G036082F03AtanRatio) = N3.frac (63892907358) 1099511627776 := root129_rdn_cert (63892907358 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G036082F03AtanDown = N3.frac (31946453679) (549755813888) := by simp only [q11EdgeS005G036082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (63892907358 : Int) * 549755813888 = (31946453679 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G036082F03AtanRatio) = q11EdgeS005G036082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G036082F03AtanUp_exact : rup q11EdgeS005G036082F03AtanRatio = q11EdgeS005G036082F03AtanUp := by
  have hBridge1 : q11EdgeS005G036082F03AtanRatio = N3.frac (5780955085150000000000) (99482518460181485914323) := by simp only [q11EdgeS005G036082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (99482518460181485914323 : Nat) := by decide +kernel
  have hInt3 : ((63892907359 : Int)-1) * 99482518460181485914323 < (5780955085150000000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (5780955085150000000000 : Int) * 1099511627776 ≤ (63892907359 : Int) * 99482518460181485914323 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G036082F03AtanRatio) = N3.frac (63892907359) 1099511627776 := root129_rup_cert (63892907359 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G036082F03AtanUp = N3.frac (63892907359) (1099511627776) := by simp only [q11EdgeS005G036082F03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (63892907359 : Int) * 1099511627776 = (63892907359 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G036082F03AtanRatio) = q11EdgeS005G036082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G036082F03AtanH0 : Rat := ((138539262080051035313151661586315536984636561390501167426672488781837801835544115685012994829348771979396119934658235739 : Rat) / (55 * 2 ^ 390))
def q11EdgeS005G036082F03AtanH1 : Rat := ((457975925702655785964442374127929988119488600634557927192261787889319905104842457950901461991823 : Rat) / (165 * 2 ^ 312))
def q11EdgeS005G036082F03AtanH2 : Rat := ((302946288644690736342333894330576994535477485401750574532220989046914459 : Rat) / (55 * 2 ^ 234))
def q11EdgeS005G036082F03AtanH3 : Rat := ((1002150704383157838317987516985721025666395377351 : Rat) / (77 * 2 ^ 156))
def q11EdgeS005G036082F03AtanH4 : Rat := ((3315360820816249796726615 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G036082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G036082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G036082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G036082F03AtanP1 : Rat := ((1020575902664492635041 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G036082F03AtanP2 : Rat := ((1041575173099443945200201225987731621071681 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G036082F03AtanP3 : Rat := ((1063006522478890171437269143071889557049179556055501828033373921 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G036082F03AtanP4 : Rat := ((1084878841217136617861293321422947942642806804839842959838276453283340821654940165761 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G036082F03AtanP5 : Rat := ((1107201202656787981531620493245342485054276472714049117467611845802575476287982571196735316623716217031201 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G036082F03AtanP6 : Rat := ((1129982866832663235348366222208756458602583499691742399391301350282602317026426578062274517314905812148564363247168994602914241 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G036082F03AtanH6_exact : hsum (-q11EdgeS005G036082F03AtanDown ^ 2) 6 0 = q11EdgeS005G036082F03AtanH6 := by
  have hBridge1 : q11EdgeS005G036082F03AtanDown = N3.frac (31946453679) (549755813888) := by simp only [q11EdgeS005G036082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31946453679 : Int) * (31946453679 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1020575902664492635041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G036082F03AtanDown * q11EdgeS005G036082F03AtanDown) = N3.frac (1020575902664492635041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082F03AtanDown ^ 2) = (q11EdgeS005G036082F03AtanDown * q11EdgeS005G036082F03AtanDown) := pow_two q11EdgeS005G036082F03AtanDown
  have hBridge8 : (q11EdgeS005G036082F03AtanDown ^ 2) = N3.frac (1020575902664492635041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082F03AtanDown ^ 2)) = N3.frac (-1020575902664492635041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1020575902664492635041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082F03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G036082F03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G036082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G036082F03AtanH5_exact : hsum (-q11EdgeS005G036082F03AtanDown ^ 2) 5 1 = q11EdgeS005G036082F03AtanH5 := by
  have hBridge1 : q11EdgeS005G036082F03AtanDown = N3.frac (31946453679) (549755813888) := by simp only [q11EdgeS005G036082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31946453679 : Int) * (31946453679 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1020575902664492635041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G036082F03AtanDown * q11EdgeS005G036082F03AtanDown) = N3.frac (1020575902664492635041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082F03AtanDown ^ 2) = (q11EdgeS005G036082F03AtanDown * q11EdgeS005G036082F03AtanDown) := pow_two q11EdgeS005G036082F03AtanDown
  have hBridge8 : (q11EdgeS005G036082F03AtanDown ^ 2) = N3.frac (1020575902664492635041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082F03AtanDown ^ 2)) = N3.frac (-1020575902664492635041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1020575902664492635041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082F03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G036082F03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G036082F03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G036082F03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-1020575902664492635041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G036082F03AtanDown ^ 2)) * q11EdgeS005G036082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G036082F03AtanDown ^ 2)) * q11EdgeS005G036082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G036082F03AtanDown ^ 2)) * q11EdgeS005G036082F03AtanH6)) = q11EdgeS005G036082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G036082F03AtanDown ^ 2) 5 0 q11EdgeS005G036082F03AtanH6 q11EdgeS005G036082F03AtanH5 q11EdgeS005G036082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_84ce763097350b0b : q11EdgeS005G036082F03AtanH4 = N3.frac (3315360820816249796726615) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G036082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082F03AtanH4_exact : hsum (-q11EdgeS005G036082F03AtanDown ^ 2) 4 2 = q11EdgeS005G036082F03AtanH4 := by
  have hBridge1 : q11EdgeS005G036082F03AtanDown = N3.frac (31946453679) (549755813888) := by simp only [q11EdgeS005G036082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31946453679 : Int) * (31946453679 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1020575902664492635041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G036082F03AtanDown * q11EdgeS005G036082F03AtanDown) = N3.frac (1020575902664492635041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082F03AtanDown ^ 2) = (q11EdgeS005G036082F03AtanDown * q11EdgeS005G036082F03AtanDown) := pow_two q11EdgeS005G036082F03AtanDown
  have hBridge8 : (q11EdgeS005G036082F03AtanDown ^ 2) = N3.frac (1020575902664492635041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082F03AtanDown ^ 2)) = N3.frac (-1020575902664492635041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1020575902664492635041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082F03AtanH4 = N3.frac (3315360820816249796726615) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_84ce763097350b0b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G036082F03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G036082F03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1020575902664492635041 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1020575902664492635041 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G036082F03AtanDown ^ 2)) * q11EdgeS005G036082F03AtanH5) = N3.frac (-1020575902664492635041) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1020575902664492635041 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3315360820816249796726615 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G036082F03AtanDown ^ 2)) * q11EdgeS005G036082F03AtanH5)) = N3.frac (3315360820816249796726615) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3315360820816249796726615 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3315360820816249796726615 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G036082F03AtanDown ^ 2)) * q11EdgeS005G036082F03AtanH5)) = q11EdgeS005G036082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G036082F03AtanDown ^ 2) 4 1 q11EdgeS005G036082F03AtanH5 q11EdgeS005G036082F03AtanH4 q11EdgeS005G036082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1b79c319caf904eb : q11EdgeS005G036082F03AtanH3 = N3.frac (1002150704383157838317987516985721025666395377351) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G036082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082F03AtanH3_exact : hsum (-q11EdgeS005G036082F03AtanDown ^ 2) 3 3 = q11EdgeS005G036082F03AtanH3 := by
  have hBridge1 : q11EdgeS005G036082F03AtanDown = N3.frac (31946453679) (549755813888) := by simp only [q11EdgeS005G036082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31946453679 : Int) * (31946453679 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1020575902664492635041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G036082F03AtanDown * q11EdgeS005G036082F03AtanDown) = N3.frac (1020575902664492635041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082F03AtanDown ^ 2) = (q11EdgeS005G036082F03AtanDown * q11EdgeS005G036082F03AtanDown) := pow_two q11EdgeS005G036082F03AtanDown
  have hBridge8 : (q11EdgeS005G036082F03AtanDown ^ 2) = N3.frac (1020575902664492635041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082F03AtanDown ^ 2)) = N3.frac (-1020575902664492635041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1020575902664492635041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082F03AtanH3 = N3.frac (1002150704383157838317987516985721025666395377351) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1b79c319caf904eb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G036082F03AtanH4 = N3.frac (3315360820816249796726615) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_84ce763097350b0b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1020575902664492635041 : Int) * (3315360820816249796726615 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-375953040262559706720829358103364335294035135 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G036082F03AtanDown ^ 2)) * q11EdgeS005G036082F03AtanH4) = N3.frac (-375953040262559706720829358103364335294035135) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-375953040262559706720829358103364335294035135 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1002150704383157838317987516985721025666395377351 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G036082F03AtanDown ^ 2)) * q11EdgeS005G036082F03AtanH4)) = N3.frac (1002150704383157838317987516985721025666395377351) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1002150704383157838317987516985721025666395377351 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1002150704383157838317987516985721025666395377351 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G036082F03AtanDown ^ 2)) * q11EdgeS005G036082F03AtanH4)) = q11EdgeS005G036082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G036082F03AtanDown ^ 2) 3 2 q11EdgeS005G036082F03AtanH4 q11EdgeS005G036082F03AtanH3 q11EdgeS005G036082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3499b42307d3aecb : q11EdgeS005G036082F03AtanH2 = N3.frac (302946288644690736342333894330576994535477485401750574532220989046914459) (((55 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G036082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082F03AtanH2_exact : hsum (-q11EdgeS005G036082F03AtanDown ^ 2) 2 4 = q11EdgeS005G036082F03AtanH2 := by
  have hBridge1 : q11EdgeS005G036082F03AtanDown = N3.frac (31946453679) (549755813888) := by simp only [q11EdgeS005G036082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31946453679 : Int) * (31946453679 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1020575902664492635041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G036082F03AtanDown * q11EdgeS005G036082F03AtanDown) = N3.frac (1020575902664492635041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082F03AtanDown ^ 2) = (q11EdgeS005G036082F03AtanDown * q11EdgeS005G036082F03AtanDown) := pow_two q11EdgeS005G036082F03AtanDown
  have hBridge8 : (q11EdgeS005G036082F03AtanDown ^ 2) = N3.frac (1020575902664492635041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082F03AtanDown ^ 2)) = N3.frac (-1020575902664492635041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1020575902664492635041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082F03AtanH2 = N3.frac (302946288644690736342333894330576994535477485401750574532220989046914459) (((55 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3499b42307d3aecb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G036082F03AtanH3 = N3.frac (1002150704383157838317987516985721025666395377351) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1b79c319caf904eb
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1020575902664492635041 : Int) * (1002150704383157838317987516985721025666395377351 : Int) * (((11 * 2 ^ 234 : Nat) : Int) : Int) = (-146110122818814060959072721922425074474261874749286778986015360050913 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G036082F03AtanDown ^ 2)) * q11EdgeS005G036082F03AtanH3) = N3.frac (-146110122818814060959072721922425074474261874749286778986015360050913) (((11 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 234 : Nat) : Int) + (-146110122818814060959072721922425074474261874749286778986015360050913 : Int) * 5) * (((55 * 2 ^ 234 : Nat) : Int) : Int) = (302946288644690736342333894330576994535477485401750574532220989046914459 : Int) * 5 * ((11 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G036082F03AtanDown ^ 2)) * q11EdgeS005G036082F03AtanH3)) = N3.frac (302946288644690736342333894330576994535477485401750574532220989046914459) (((55 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (302946288644690736342333894330576994535477485401750574532220989046914459 : Int) * ((55 * 2 ^ 234 : Nat) : Int) = (302946288644690736342333894330576994535477485401750574532220989046914459 : Int) * ((55 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G036082F03AtanDown ^ 2)) * q11EdgeS005G036082F03AtanH3)) = q11EdgeS005G036082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G036082F03AtanDown ^ 2) 2 3 q11EdgeS005G036082F03AtanH3 q11EdgeS005G036082F03AtanH2 q11EdgeS005G036082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_100fef39e388502c : q11EdgeS005G036082F03AtanH1 = N3.frac (457975925702655785964442374127929988119488600634557927192261787889319905104842457950901461991823) (((165 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G036082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082F03AtanH1_exact : hsum (-q11EdgeS005G036082F03AtanDown ^ 2) 1 5 = q11EdgeS005G036082F03AtanH1 := by
  have hBridge1 : q11EdgeS005G036082F03AtanDown = N3.frac (31946453679) (549755813888) := by simp only [q11EdgeS005G036082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31946453679 : Int) * (31946453679 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1020575902664492635041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G036082F03AtanDown * q11EdgeS005G036082F03AtanDown) = N3.frac (1020575902664492635041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082F03AtanDown ^ 2) = (q11EdgeS005G036082F03AtanDown * q11EdgeS005G036082F03AtanDown) := pow_two q11EdgeS005G036082F03AtanDown
  have hBridge8 : (q11EdgeS005G036082F03AtanDown ^ 2) = N3.frac (1020575902664492635041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082F03AtanDown ^ 2)) = N3.frac (-1020575902664492635041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1020575902664492635041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082F03AtanH1 = N3.frac (457975925702655785964442374127929988119488600634557927192261787889319905104842457950901461991823) (((165 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_100fef39e388502c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G036082F03AtanH2 = N3.frac (302946288644690736342333894330576994535477485401750574532220989046914459) (((55 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3499b42307d3aecb
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-1020575902664492635041 : Int) * (302946288644690736342333894330576994535477485401750574532220989046914459 : Int) * (((55 * 2 ^ 312 : Nat) : Int) : Int) = (-309179681992413183371023518978241334062066363501397117015977513745038035280678406031432957819 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((55 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G036082F03AtanDown ^ 2)) * q11EdgeS005G036082F03AtanH2) = N3.frac (-309179681992413183371023518978241334062066363501397117015977513745038035280678406031432957819) (((55 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((55 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 312 : Nat) : Int) + (-309179681992413183371023518978241334062066363501397117015977513745038035280678406031432957819 : Int) * 3) * (((165 * 2 ^ 312 : Nat) : Int) : Int) = (457975925702655785964442374127929988119488600634557927192261787889319905104842457950901461991823 : Int) * 3 * ((55 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G036082F03AtanDown ^ 2)) * q11EdgeS005G036082F03AtanH2)) = N3.frac (457975925702655785964442374127929988119488600634557927192261787889319905104842457950901461991823) (((165 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (457975925702655785964442374127929988119488600634557927192261787889319905104842457950901461991823 : Int) * ((165 * 2 ^ 312 : Nat) : Int) = (457975925702655785964442374127929988119488600634557927192261787889319905104842457950901461991823 : Int) * ((165 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G036082F03AtanDown ^ 2)) * q11EdgeS005G036082F03AtanH2)) = q11EdgeS005G036082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G036082F03AtanDown ^ 2) 1 4 q11EdgeS005G036082F03AtanH2 q11EdgeS005G036082F03AtanH1 q11EdgeS005G036082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_bde922005dcb4cf6 : q11EdgeS005G036082F03AtanH0 = N3.frac (138539262080051035313151661586315536984636561390501167426672488781837801835544115685012994829348771979396119934658235739) (((55 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G036082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082F03AtanH0_exact : hsum (-q11EdgeS005G036082F03AtanDown ^ 2) 0 6 = q11EdgeS005G036082F03AtanH0 := by
  have hBridge1 : q11EdgeS005G036082F03AtanDown = N3.frac (31946453679) (549755813888) := by simp only [q11EdgeS005G036082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31946453679 : Int) * (31946453679 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1020575902664492635041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G036082F03AtanDown * q11EdgeS005G036082F03AtanDown) = N3.frac (1020575902664492635041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082F03AtanDown ^ 2) = (q11EdgeS005G036082F03AtanDown * q11EdgeS005G036082F03AtanDown) := pow_two q11EdgeS005G036082F03AtanDown
  have hBridge8 : (q11EdgeS005G036082F03AtanDown ^ 2) = N3.frac (1020575902664492635041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082F03AtanDown ^ 2)) = N3.frac (-1020575902664492635041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1020575902664492635041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082F03AtanH0 = N3.frac (138539262080051035313151661586315536984636561390501167426672488781837801835544115685012994829348771979396119934658235739) (((55 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_bde922005dcb4cf6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G036082F03AtanH1 = N3.frac (457975925702655785964442374127929988119488600634557927192261787889319905104842457950901461991823) (((165 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_100fef39e388502c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-1020575902664492635041 : Int) * (457975925702655785964442374127929988119488600634557927192261787889319905104842457950901461991823 : Int) * (((55 * 2 ^ 390 : Nat) : Int) : Int) = (-155799731257531514070559566189983609244120841537204844505504001107138800126065667165222387846131076243210591221756581 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((165 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G036082F03AtanDown ^ 2)) * q11EdgeS005G036082F03AtanH1) = N3.frac (-155799731257531514070559566189983609244120841537204844505504001107138800126065667165222387846131076243210591221756581) (((55 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 390 : Nat) : Int) + (-155799731257531514070559566189983609244120841537204844505504001107138800126065667165222387846131076243210591221756581 : Int) * 1) * (((55 * 2 ^ 390 : Nat) : Int) : Int) = (138539262080051035313151661586315536984636561390501167426672488781837801835544115685012994829348771979396119934658235739 : Int) * 1 * ((55 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G036082F03AtanDown ^ 2)) * q11EdgeS005G036082F03AtanH1)) = N3.frac (138539262080051035313151661586315536984636561390501167426672488781837801835544115685012994829348771979396119934658235739) (((55 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (138539262080051035313151661586315536984636561390501167426672488781837801835544115685012994829348771979396119934658235739 : Int) * ((55 * 2 ^ 390 : Nat) : Int) = (138539262080051035313151661586315536984636561390501167426672488781837801835544115685012994829348771979396119934658235739 : Int) * ((55 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G036082F03AtanDown ^ 2)) * q11EdgeS005G036082F03AtanH1)) = q11EdgeS005G036082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G036082F03AtanDown ^ 2) 0 5 q11EdgeS005G036082F03AtanH1 q11EdgeS005G036082F03AtanH0 q11EdgeS005G036082F03AtanH1_exact hBridge33
theorem q11EdgeS005G036082F03AtanP0_exact : (q11EdgeS005G036082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G036082F03AtanP0 := by
  have hBridge1 : q11EdgeS005G036082F03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G036082F03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G036082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7f5a7abccc5e7b87 : q11EdgeS005G036082F03AtanP1 = N3.frac (1020575902664492635041) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G036082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082F03AtanP1_exact : (q11EdgeS005G036082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G036082F03AtanP1 := by
  have hBridge1 : q11EdgeS005G036082F03AtanP1 = N3.frac (1020575902664492635041) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7f5a7abccc5e7b87
  have hBridge2 : q11EdgeS005G036082F03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G036082F03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082F03AtanDown = N3.frac (31946453679) (549755813888) := by simp only [q11EdgeS005G036082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31946453679 : Int) * (31946453679 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1020575902664492635041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G036082F03AtanDown * q11EdgeS005G036082F03AtanDown) = N3.frac (1020575902664492635041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082F03AtanDown ^ 2) = (q11EdgeS005G036082F03AtanDown * q11EdgeS005G036082F03AtanDown) := pow_two q11EdgeS005G036082F03AtanDown
  have hBridge10 : (q11EdgeS005G036082F03AtanDown ^ 2) = N3.frac (1020575902664492635041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1020575902664492635041 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1020575902664492635041 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G036082F03AtanP0 * (q11EdgeS005G036082F03AtanDown ^ 2)) = N3.frac (1020575902664492635041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1020575902664492635041 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1020575902664492635041 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082F03AtanP0 * (q11EdgeS005G036082F03AtanDown ^ 2)) = q11EdgeS005G036082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082F03AtanDown ^ 2) 0 q11EdgeS005G036082F03AtanP0 q11EdgeS005G036082F03AtanP1 q11EdgeS005G036082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3d008fb78058c67f : q11EdgeS005G036082F03AtanP2 = N3.frac (1041575173099443945200201225987731621071681) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G036082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082F03AtanP2_exact : (q11EdgeS005G036082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G036082F03AtanP2 := by
  have hBridge1 : q11EdgeS005G036082F03AtanP2 = N3.frac (1041575173099443945200201225987731621071681) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3d008fb78058c67f
  have hBridge2 : q11EdgeS005G036082F03AtanP1 = N3.frac (1020575902664492635041) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7f5a7abccc5e7b87
  have hBridge3 : q11EdgeS005G036082F03AtanDown = N3.frac (31946453679) (549755813888) := by simp only [q11EdgeS005G036082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31946453679 : Int) * (31946453679 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1020575902664492635041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G036082F03AtanDown * q11EdgeS005G036082F03AtanDown) = N3.frac (1020575902664492635041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082F03AtanDown ^ 2) = (q11EdgeS005G036082F03AtanDown * q11EdgeS005G036082F03AtanDown) := pow_two q11EdgeS005G036082F03AtanDown
  have hBridge10 : (q11EdgeS005G036082F03AtanDown ^ 2) = N3.frac (1020575902664492635041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1020575902664492635041 : Int) * (1020575902664492635041 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1041575173099443945200201225987731621071681 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G036082F03AtanP1 * (q11EdgeS005G036082F03AtanDown ^ 2)) = N3.frac (1041575173099443945200201225987731621071681) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1041575173099443945200201225987731621071681 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1041575173099443945200201225987731621071681 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082F03AtanP1 * (q11EdgeS005G036082F03AtanDown ^ 2)) = q11EdgeS005G036082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082F03AtanDown ^ 2) 1 q11EdgeS005G036082F03AtanP1 q11EdgeS005G036082F03AtanP2 q11EdgeS005G036082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_053127ab78ed38cb : q11EdgeS005G036082F03AtanP3 = N3.frac (1063006522478890171437269143071889557049179556055501828033373921) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G036082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082F03AtanP3_exact : (q11EdgeS005G036082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G036082F03AtanP3 := by
  have hBridge1 : q11EdgeS005G036082F03AtanP3 = N3.frac (1063006522478890171437269143071889557049179556055501828033373921) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_053127ab78ed38cb
  have hBridge2 : q11EdgeS005G036082F03AtanP2 = N3.frac (1041575173099443945200201225987731621071681) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3d008fb78058c67f
  have hBridge3 : q11EdgeS005G036082F03AtanDown = N3.frac (31946453679) (549755813888) := by simp only [q11EdgeS005G036082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31946453679 : Int) * (31946453679 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1020575902664492635041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G036082F03AtanDown * q11EdgeS005G036082F03AtanDown) = N3.frac (1020575902664492635041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082F03AtanDown ^ 2) = (q11EdgeS005G036082F03AtanDown * q11EdgeS005G036082F03AtanDown) := pow_two q11EdgeS005G036082F03AtanDown
  have hBridge10 : (q11EdgeS005G036082F03AtanDown ^ 2) = N3.frac (1020575902664492635041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1041575173099443945200201225987731621071681 : Int) * (1020575902664492635041 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (1063006522478890171437269143071889557049179556055501828033373921 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G036082F03AtanP2 * (q11EdgeS005G036082F03AtanDown ^ 2)) = N3.frac (1063006522478890171437269143071889557049179556055501828033373921) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1063006522478890171437269143071889557049179556055501828033373921 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (1063006522478890171437269143071889557049179556055501828033373921 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082F03AtanP2 * (q11EdgeS005G036082F03AtanDown ^ 2)) = q11EdgeS005G036082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082F03AtanDown ^ 2) 2 q11EdgeS005G036082F03AtanP2 q11EdgeS005G036082F03AtanP3 q11EdgeS005G036082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9bf11df798447dd5 : q11EdgeS005G036082F03AtanP4 = N3.frac (1084878841217136617861293321422947942642806804839842959838276453283340821654940165761) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G036082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082F03AtanP4_exact : (q11EdgeS005G036082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G036082F03AtanP4 := by
  have hBridge1 : q11EdgeS005G036082F03AtanP4 = N3.frac (1084878841217136617861293321422947942642806804839842959838276453283340821654940165761) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9bf11df798447dd5
  have hBridge2 : q11EdgeS005G036082F03AtanP3 = N3.frac (1063006522478890171437269143071889557049179556055501828033373921) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_053127ab78ed38cb
  have hBridge3 : q11EdgeS005G036082F03AtanDown = N3.frac (31946453679) (549755813888) := by simp only [q11EdgeS005G036082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31946453679 : Int) * (31946453679 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1020575902664492635041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G036082F03AtanDown * q11EdgeS005G036082F03AtanDown) = N3.frac (1020575902664492635041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082F03AtanDown ^ 2) = (q11EdgeS005G036082F03AtanDown * q11EdgeS005G036082F03AtanDown) := pow_two q11EdgeS005G036082F03AtanDown
  have hBridge10 : (q11EdgeS005G036082F03AtanDown ^ 2) = N3.frac (1020575902664492635041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1063006522478890171437269143071889557049179556055501828033373921 : Int) * (1020575902664492635041 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (1084878841217136617861293321422947942642806804839842959838276453283340821654940165761 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G036082F03AtanP3 * (q11EdgeS005G036082F03AtanDown ^ 2)) = N3.frac (1084878841217136617861293321422947942642806804839842959838276453283340821654940165761) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1084878841217136617861293321422947942642806804839842959838276453283340821654940165761 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (1084878841217136617861293321422947942642806804839842959838276453283340821654940165761 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082F03AtanP3 * (q11EdgeS005G036082F03AtanDown ^ 2)) = q11EdgeS005G036082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082F03AtanDown ^ 2) 3 q11EdgeS005G036082F03AtanP3 q11EdgeS005G036082F03AtanP4 q11EdgeS005G036082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_07d397eb924cf0c0 : q11EdgeS005G036082F03AtanP5 = N3.frac (1107201202656787981531620493245342485054276472714049117467611845802575476287982571196735316623716217031201) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G036082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082F03AtanP5_exact : (q11EdgeS005G036082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G036082F03AtanP5 := by
  have hBridge1 : q11EdgeS005G036082F03AtanP5 = N3.frac (1107201202656787981531620493245342485054276472714049117467611845802575476287982571196735316623716217031201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_07d397eb924cf0c0
  have hBridge2 : q11EdgeS005G036082F03AtanP4 = N3.frac (1084878841217136617861293321422947942642806804839842959838276453283340821654940165761) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9bf11df798447dd5
  have hBridge3 : q11EdgeS005G036082F03AtanDown = N3.frac (31946453679) (549755813888) := by simp only [q11EdgeS005G036082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31946453679 : Int) * (31946453679 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1020575902664492635041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G036082F03AtanDown * q11EdgeS005G036082F03AtanDown) = N3.frac (1020575902664492635041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082F03AtanDown ^ 2) = (q11EdgeS005G036082F03AtanDown * q11EdgeS005G036082F03AtanDown) := pow_two q11EdgeS005G036082F03AtanDown
  have hBridge10 : (q11EdgeS005G036082F03AtanDown ^ 2) = N3.frac (1020575902664492635041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1084878841217136617861293321422947942642806804839842959838276453283340821654940165761 : Int) * (1020575902664492635041 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1107201202656787981531620493245342485054276472714049117467611845802575476287982571196735316623716217031201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G036082F03AtanP4 * (q11EdgeS005G036082F03AtanDown ^ 2)) = N3.frac (1107201202656787981531620493245342485054276472714049117467611845802575476287982571196735316623716217031201) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1107201202656787981531620493245342485054276472714049117467611845802575476287982571196735316623716217031201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1107201202656787981531620493245342485054276472714049117467611845802575476287982571196735316623716217031201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082F03AtanP4 * (q11EdgeS005G036082F03AtanDown ^ 2)) = q11EdgeS005G036082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082F03AtanDown ^ 2) 4 q11EdgeS005G036082F03AtanP4 q11EdgeS005G036082F03AtanP5 q11EdgeS005G036082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e68debeeadedcc8a : q11EdgeS005G036082F03AtanP6 = N3.frac (1129982866832663235348366222208756458602583499691742399391301350282602317026426578062274517314905812148564363247168994602914241) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G036082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082F03AtanP6_exact : (q11EdgeS005G036082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G036082F03AtanP6 := by
  have hBridge1 : q11EdgeS005G036082F03AtanP6 = N3.frac (1129982866832663235348366222208756458602583499691742399391301350282602317026426578062274517314905812148564363247168994602914241) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e68debeeadedcc8a
  have hBridge2 : q11EdgeS005G036082F03AtanP5 = N3.frac (1107201202656787981531620493245342485054276472714049117467611845802575476287982571196735316623716217031201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_07d397eb924cf0c0
  have hBridge3 : q11EdgeS005G036082F03AtanDown = N3.frac (31946453679) (549755813888) := by simp only [q11EdgeS005G036082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31946453679 : Int) * (31946453679 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1020575902664492635041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G036082F03AtanDown * q11EdgeS005G036082F03AtanDown) = N3.frac (1020575902664492635041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082F03AtanDown ^ 2) = (q11EdgeS005G036082F03AtanDown * q11EdgeS005G036082F03AtanDown) := pow_two q11EdgeS005G036082F03AtanDown
  have hBridge10 : (q11EdgeS005G036082F03AtanDown ^ 2) = N3.frac (1020575902664492635041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1107201202656787981531620493245342485054276472714049117467611845802575476287982571196735316623716217031201 : Int) * (1020575902664492635041 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1129982866832663235348366222208756458602583499691742399391301350282602317026426578062274517314905812148564363247168994602914241 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G036082F03AtanP5 * (q11EdgeS005G036082F03AtanDown ^ 2)) = N3.frac (1129982866832663235348366222208756458602583499691742399391301350282602317026426578062274517314905812148564363247168994602914241) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1129982866832663235348366222208756458602583499691742399391301350282602317026426578062274517314905812148564363247168994602914241 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1129982866832663235348366222208756458602583499691742399391301350282602317026426578062274517314905812148564363247168994602914241 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082F03AtanP5 * (q11EdgeS005G036082F03AtanDown ^ 2)) = q11EdgeS005G036082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082F03AtanDown ^ 2) 5 q11EdgeS005G036082F03AtanP5 q11EdgeS005G036082F03AtanP6 q11EdgeS005G036082F03AtanP5_exact hBridge19
def q11EdgeS005G036082F03AtanSeries : QI := ⟨((17389157419424242656455612224332919494235669032123521386659858575830158801107523668144834451281319218486208976596645369086522430030760749393548374016082087 : Rat) / (715 * 2 ^ 507)), ((17389157419696713694414295719980195217771773182086690784030594582345722588592259317735541279044147732510139538362479173368533929426273433054980342116695897 : Rat) / (715 * 2 ^ 507))⟩
def q11EdgeS005G036082F03AtanShifted : QI := ⟨((17389157419424242656455612224332919494235669032123521386659858575830158801107523668144834451281319218486208976596645369086522430030760749393548374016082087 : Rat) / (715 * 2 ^ 507)), ((17389157419696713694414295719980195217771773182086690784030594582345722588592259317735541279044147732510139538362479173368533929426273433054980342116695897 : Rat) / (715 * 2 ^ 507))⟩
def q11EdgeS005G036082F03AtanPositive : QI := ⟨((8643934611665193802248424715710884495735184288437072655421191599846845788584847156077090221730814889197821101343189957913255164202312244184775296946714881713098404069067 : Rat) / (13637542724609375 * 2 ^ 507)), ((8643934611670390774894309936006228853097056766068288299674446898590758871378126608966179761315882782995476492197342018357023803691529700471305787530058596729677138166069 : Rat) / (13637542724609375 * 2 ^ 507))⟩
def q11EdgeS005G036082F03AtanValue : QI := ⟨((831643845683 : Rat) / 549755813888), ((207910961421 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_eb3e67d8a012b324 : q11EdgeS005G036082F03AtanSeries.lo = N3.frac (17389157419424242656455612224332919494235669032123521386659858575830158801107523668144834451281319218486208976596645369086522430030760749393548374016082087) (((715 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G036082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_92ab29ea2506915d : q11EdgeS005G036082F03AtanSeries.hi = N3.frac (17389157419696713694414295719980195217771773182086690784030594582345722588592259317735541279044147732510139538362479173368533929426273433054980342116695897) (((715 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G036082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082F03AtanSeries_exact : atser q11EdgeS005G036082F03AtanRatio = q11EdgeS005G036082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G036082F03AtanRatio q11EdgeS005G036082F03AtanDown q11EdgeS005G036082F03AtanUp q11EdgeS005G036082F03AtanH0 q11EdgeS005G036082F03AtanP6 q11EdgeS005G036082F03AtanSeries
    q11EdgeS005G036082F03AtanDown_exact q11EdgeS005G036082F03AtanUp_exact q11EdgeS005G036082F03AtanH0_exact q11EdgeS005G036082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082F03AtanDown = N3.frac (31946453679) (549755813888) := by simp only [q11EdgeS005G036082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G036082F03AtanUp = N3.frac (63892907359) (1099511627776) := by simp only [q11EdgeS005G036082F03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G036082F03AtanH0 = N3.frac (138539262080051035313151661586315536984636561390501167426672488781837801835544115685012994829348771979396119934658235739) (((55 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_bde922005dcb4cf6
  have hBridge7 : q11EdgeS005G036082F03AtanP6 = N3.frac (1129982866832663235348366222208756458602583499691742399391301350282602317026426578062274517314905812148564363247168994602914241) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e68debeeadedcc8a
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 549755813888 ≤ (31946453679 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G036082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (31946453679 : Int) * (138539262080051035313151661586315536984636561390501167426672488781837801835544115685012994829348771979396119934658235739 : Int) * (((55 * 2 ^ 429 : Nat) : Int) : Int) = (4425838118763191589587592816369112962557703243111485375791616291972628472830391267492284993828857053775311287884887834731825833781 : Int) * 549755813888 * ((55 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G036082F03AtanDown * q11EdgeS005G036082F03AtanH0) = N3.frac (4425838118763191589587592816369112962557703243111485375791616291972628472830391267492284993828857053775311287884887834731825833781) (((55 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (31946453679 : Int) * (1129982866832663235348366222208756458602583499691742399391301350282602317026426578062274517314905812148564363247168994602914241 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (36098945313333301492262856946120259272939514842631959340954526382333308480462809694960930444782721984051986896825814313967000798515942639 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G036082F03AtanDown * q11EdgeS005G036082F03AtanP6) = N3.frac (36098945313333301492262856946120259272939514842631959340954526382333308480462809694960930444782721984051986896825814313967000798515942639) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (36098945313333301492262856946120259272939514842631959340954526382333308480462809694960930444782721984051986896825814313967000798515942639 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (36098945313333301492262856946120259272939514842631959340954526382333308480462809694960930444782721984051986896825814313967000798515942639 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G036082F03AtanDown * q11EdgeS005G036082F03AtanP6) / (13 : Rat)) = N3.frac (36098945313333301492262856946120259272939514842631959340954526382333308480462809694960930444782721984051986896825814313967000798515942639) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : ((4425838118763191589587592816369112962557703243111485375791616291972628472830391267492284993828857053775311287884887834731825833781 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (36098945313333301492262856946120259272939514842631959340954526382333308480462809694960930444782721984051986896825814313967000798515942639 : Int) * ((55 * 2 ^ 429 : Nat) : Int)) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (17389157419424242656455612224332919494235669032123521386659858575830158801107523668144834451281319218486208976596645369086522430030760749393548374016082087 : Int) * ((55 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G036082F03AtanDown * q11EdgeS005G036082F03AtanH0) - ((q11EdgeS005G036082F03AtanDown * q11EdgeS005G036082F03AtanP6) / (13 : Rat))) = N3.frac (17389157419424242656455612224332919494235669032123521386659858575830158801107523668144834451281319218486208976596645369086522430030760749393548374016082087) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt37 : ((4425838118763191589587592816369112962557703243111485375791616291972628472830391267492284993828857053775311287884887834731825833781 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (36098945313333301492262856946120259272939514842631959340954526382333308480462809694960930444782721984051986896825814313967000798515942639 : Int) * ((55 * 2 ^ 429 : Nat) : Int)) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (17389157419424246627339596690996083643149933105352041410006491265345686306105425724808767302190385664188557902696063614805081080870335285763636210769772377 : Int) * ((55 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G036082F03AtanDown * q11EdgeS005G036082F03AtanH0) + ((q11EdgeS005G036082F03AtanDown * q11EdgeS005G036082F03AtanP6) / (13 : Rat))) = N3.frac (17389157419424246627339596690996083643149933105352041410006491265345686306105425724808767302190385664188557902696063614805081080870335285763636210769772377) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((63892907359 : Int) * 549755813888 - (31946453679 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge43 : (q11EdgeS005G036082F03AtanUp - q11EdgeS005G036082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt47 : ((17389157419424246627339596690996083643149933105352041410006491265345686306105425724808767302190385664188557902696063614805081080870335285763636210769772377 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 507 : Nat) : Int)) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (17389157419696713694414295719980195217771773182086690784030594582345722588592259317735541279044147732510139538362479173368533929426273433054980342116695897 : Int) * ((715 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G036082F03AtanDown * q11EdgeS005G036082F03AtanH0) + ((q11EdgeS005G036082F03AtanDown * q11EdgeS005G036082F03AtanP6) / (13 : Rat))) + (q11EdgeS005G036082F03AtanUp - q11EdgeS005G036082F03AtanDown)) = N3.frac (17389157419696713694414295719980195217771773182086690784030594582345722588592259317735541279044147732510139538362479173368533929426273433054980342116695897) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G036082F03AtanSeries.lo = N3.frac (17389157419424242656455612224332919494235669032123521386659858575830158801107523668144834451281319218486208976596645369086522430030760749393548374016082087) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_eb3e67d8a012b324
  have hBridge52 : q11EdgeS005G036082F03AtanSeries.hi = N3.frac (17389157419696713694414295719980195217771773182086690784030594582345722588592259317735541279044147732510139538362479173368533929426273433054980342116695897) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_92ab29ea2506915d
  have hInt53 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt54 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (17389157419424242656455612224332919494235669032123521386659858575830158801107523668144834451281319218486208976596645369086522430030760749393548374016082087 : Int) * ((715 * 2 ^ 507 : Nat) : Int) = (17389157419424242656455612224332919494235669032123521386659858575830158801107523668144834451281319218486208976596645369086522430030760749393548374016082087 : Int) * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G036082F03AtanDown * q11EdgeS005G036082F03AtanH0) - ((q11EdgeS005G036082F03AtanDown * q11EdgeS005G036082F03AtanP6) / (13 : Rat))) = q11EdgeS005G036082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt58 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (17389157419696713694414295719980195217771773182086690784030594582345722588592259317735541279044147732510139538362479173368533929426273433054980342116695897 : Int) * ((715 * 2 ^ 507 : Nat) : Int) = (17389157419696713694414295719980195217771773182086690784030594582345722588592259317735541279044147732510139538362479173368533929426273433054980342116695897 : Int) * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G036082F03AtanDown * q11EdgeS005G036082F03AtanH0) + ((q11EdgeS005G036082F03AtanDown * q11EdgeS005G036082F03AtanP6) / (13 : Rat))) + (q11EdgeS005G036082F03AtanUp - q11EdgeS005G036082F03AtanDown)) = q11EdgeS005G036082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_d4634eeb8cb2667f : q11EdgeS005G036082F03AtanShifted.lo = N3.frac (17389157419424242656455612224332919494235669032123521386659858575830158801107523668144834451281319218486208976596645369086522430030760749393548374016082087) (((715 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G036082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8e5d16e7086ef1cb : q11EdgeS005G036082F03AtanShifted.hi = N3.frac (17389157419696713694414295719980195217771773182086690784030594582345722588592259317735541279044147732510139538362479173368533929426273433054980342116695897) (((715 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G036082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082F03AtanShifted_exact : atanS q11EdgeS005G036082F03AtanReduced = q11EdgeS005G036082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G036082F03AtanReduced q11EdgeS005G036082F03AtanRatio q11EdgeS005G036082F03AtanIndex q11EdgeS005G036082F03AtanSeries q11EdgeS005G036082F03AtanShifted
    q11EdgeS005G036082F03AtanIndex_exact q11EdgeS005G036082F03AtanRatio_exact q11EdgeS005G036082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082F03AtanSeries.lo = N3.frac (17389157419424242656455612224332919494235669032123521386659858575830158801107523668144834451281319218486208976596645369086522430030760749393548374016082087) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_eb3e67d8a012b324
  have hBridge5 : q11EdgeS005G036082F03AtanSeries.hi = N3.frac (17389157419696713694414295719980195217771773182086690784030594582345722588592259317735541279044147732510139538362479173368533929426273433054980342116695897) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_92ab29ea2506915d
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt8 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt9 : ((0 : Int) * ((715 * 2 ^ 507 : Nat) : Int) + (17389157419424242656455612224332919494235669032123521386659858575830158801107523668144834451281319218486208976596645369086522430030760749393548374016082087 : Int) * 1) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (17389157419424242656455612224332919494235669032123521386659858575830158801107523668144834451281319218486208976596645369086522430030760749393548374016082087 : Int) * 1 * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS005G036082F03AtanSeries.lo) = N3.frac (17389157419424242656455612224332919494235669032123521386659858575830158801107523668144834451281319218486208976596645369086522430030760749393548374016082087) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt13 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt14 : ((0 : Int) * ((715 * 2 ^ 507 : Nat) : Int) + (17389157419696713694414295719980195217771773182086690784030594582345722588592259317735541279044147732510139538362479173368533929426273433054980342116695897 : Int) * 1) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (17389157419696713694414295719980195217771773182086690784030594582345722588592259317735541279044147732510139538362479173368533929426273433054980342116695897 : Int) * 1 * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS005G036082F03AtanSeries.hi) = N3.frac (17389157419696713694414295719980195217771773182086690784030594582345722588592259317735541279044147732510139538362479173368533929426273433054980342116695897) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS005G036082F03AtanShifted.lo = N3.frac (17389157419424242656455612224332919494235669032123521386659858575830158801107523668144834451281319218486208976596645369086522430030760749393548374016082087) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d4634eeb8cb2667f
  have hBridge17 : q11EdgeS005G036082F03AtanShifted.hi = N3.frac (17389157419696713694414295719980195217771773182086690784030594582345722588592259317735541279044147732510139538362479173368533929426273433054980342116695897) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8e5d16e7086ef1cb
  have hInt18 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt19 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt20 : (17389157419424242656455612224332919494235669032123521386659858575830158801107523668144834451281319218486208976596645369086522430030760749393548374016082087 : Int) * ((715 * 2 ^ 507 : Nat) : Int) = (17389157419424242656455612224332919494235669032123521386659858575830158801107523668144834451281319218486208976596645369086522430030760749393548374016082087 : Int) * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS005G036082F03AtanSeries.lo) = q11EdgeS005G036082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt23 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt24 : (17389157419696713694414295719980195217771773182086690784030594582345722588592259317735541279044147732510139538362479173368533929426273433054980342116695897 : Int) * ((715 * 2 ^ 507 : Nat) : Int) = (17389157419696713694414295719980195217771773182086690784030594582345722588592259317735541279044147732510139538362479173368533929426273433054980342116695897 : Int) * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS005G036082F03AtanSeries.hi) = q11EdgeS005G036082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS005G036082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_1fa80a56f616fe9e : q11EdgeS005G036082F03AtanPositive.lo = N3.frac (8643934611665193802248424715710884495735184288437072655421191599846845788584847156077090221730814889197821101343189957913255164202312244184775296946714881713098404069067) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G036082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_86a497bcb33b8426 : q11EdgeS005G036082F03AtanPositive.hi = N3.frac (8643934611670390774894309936006228853097056766068288299674446898590758871378126608966179761315882782995476492197342018357023803691529700471305787530058596729677138166069) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G036082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082F03AtanPositive_exact : atanP q11EdgeS005G036082F03AtanMagnitude = q11EdgeS005G036082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G036082F03AtanMagnitude q11EdgeS005G036082F03AtanReduced q11EdgeS005G036082F03AtanShifted q11EdgeS005G036082F03AtanPositive
    q11EdgeS005G036082F03AtanReduced_exact q11EdgeS005G036082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082F03AtanMagnitude = N3.frac (99482518460181485914323) (5780955085150000000000) := by simp only [q11EdgeS005G036082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (5780955085150000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 5780955085150000000000 < (99482518460181485914323 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G036082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G036082F03AtanShifted.lo = N3.frac (17389157419424242656455612224332919494235669032123521386659858575830158801107523668144834451281319218486208976596645369086522430030760749393548374016082087) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d4634eeb8cb2667f
  have hBridge24 : q11EdgeS005G036082F03AtanShifted.hi = N3.frac (17389157419696713694414295719980195217771773182086690784030594582345722588592259317735541279044147732510139538362479173368533929426273433054980342116695897) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8e5d16e7086ef1cb
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt33 : ((157079632679489661923 : Int) * ((715 * 2 ^ 507 : Nat) : Int) - (17389157419696713694414295719980195217771773182086690784030594582345722588592259317735541279044147732510139538362479173368533929426273433054980342116695897 : Int) * 100000000000000000000) * (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) = (8643934611665193802248424715710884495735184288437072655421191599846845788584847156077090221730814889197821101343189957913255164202312244184775296946714881713098404069067 : Int) * 100000000000000000000 * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G036082F03AtanShifted.hi) = N3.frac (8643934611665193802248424715710884495735184288437072655421191599846845788584847156077090221730814889197821101343189957913255164202312244184775296946714881713098404069067) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt42 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt43 : ((314159265358979323847 : Int) * ((715 * 2 ^ 507 : Nat) : Int) - (17389157419424242656455612224332919494235669032123521386659858575830158801107523668144834451281319218486208976596645369086522430030760749393548374016082087 : Int) * 200000000000000000000) * (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) = (8643934611670390774894309936006228853097056766068288299674446898590758871378126608966179761315882782995476492197342018357023803691529700471305787530058596729677138166069 : Int) * 200000000000000000000 * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G036082F03AtanShifted.lo) = N3.frac (8643934611670390774894309936006228853097056766068288299674446898590758871378126608966179761315882782995476492197342018357023803691529700471305787530058596729677138166069) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G036082F03AtanPositive.lo = N3.frac (8643934611665193802248424715710884495735184288437072655421191599846845788584847156077090221730814889197821101343189957913255164202312244184775296946714881713098404069067) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1fa80a56f616fe9e
  have hBridge46 : q11EdgeS005G036082F03AtanPositive.hi = N3.frac (8643934611670390774894309936006228853097056766068288299674446898590758871378126608966179761315882782995476492197342018357023803691529700471305787530058596729677138166069) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_86a497bcb33b8426
  have hInt47 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt48 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt49 : (8643934611665193802248424715710884495735184288437072655421191599846845788584847156077090221730814889197821101343189957913255164202312244184775296946714881713098404069067 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) = (8643934611665193802248424715710884495735184288437072655421191599846845788584847156077090221730814889197821101343189957913255164202312244184775296946714881713098404069067 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G036082F03AtanShifted.hi) = q11EdgeS005G036082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt52 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt53 : (8643934611670390774894309936006228853097056766068288299674446898590758871378126608966179761315882782995476492197342018357023803691529700471305787530058596729677138166069 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) = (8643934611670390774894309936006228853097056766068288299674446898590758871378126608966179761315882782995476492197342018357023803691529700471305787530058596729677138166069 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G036082F03AtanShifted.lo) = q11EdgeS005G036082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G036082F03AtanValue_exact : atanI q11EdgeS005G036082F03AtanArgument = q11EdgeS005G036082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G036082F03AtanArgument q11EdgeS005G036082F03AtanMagnitude q11EdgeS005G036082F03AtanPositive q11EdgeS005G036082F03AtanValue
    q11EdgeS005G036082F03AtanMagnitude_exact q11EdgeS005G036082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082F03AtanArgument = N3.frac (99482518460181485914323) (5780955085150000000000) := by simp only [q11EdgeS005G036082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (5780955085150000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 5780955085150000000000 ≤ (99482518460181485914323 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G036082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G036082F03AtanPositive.lo = N3.frac (8643934611665193802248424715710884495735184288437072655421191599846845788584847156077090221730814889197821101343189957913255164202312244184775296946714881713098404069067) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1fa80a56f616fe9e
  have hBridge10 : q11EdgeS005G036082F03AtanPositive.hi = N3.frac (8643934611670390774894309936006228853097056766068288299674446898590758871378126608966179761315882782995476492197342018357023803691529700471305787530058596729677138166069) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_86a497bcb33b8426
  have hInt11 : 0 < ((13637542724609375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt12 : (1663287691366 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) ≤ (8643934611665193802248424715710884495735184288437072655421191599846845788584847156077090221730814889197821101343189957913255164202312244184775296946714881713098404069067 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2745042595895804957680579854615653574649880831189024281205814800538812292350177582584774555971378840086307547165426910109719904547577133921140638685721678447639099604992 rfl
  have hInt13 : (8643934611665193802248424715710884495735184288437072655421191599846845788584847156077090221730814889197821101343189957913255164202312244184775296946714881713098404069067 : Int) * 1099511627776 < ((1663287691366 : Int)+1) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2969005950602587222640295714797758031392353209144938913326786098359468138385521408483433735076036863924639667559195772438108070135792143503492899464678321552360900395007 rfl
  have hBridge14 : (rdn q11EdgeS005G036082F03AtanPositive.lo) = N3.frac (1663287691366) 1099511627776 := root129_rdn_cert (1663287691366 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((13637542724609375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt16 : ((1663287691368 : Int)-1) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) < (8643934611670390774894309936006228853097056766068288299674446898590758871378126608966179761315882782995476492197342018357023803691529700471305787530058596729677138166069 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2745125902782016972754130122611298928239708433428334595490255735541480020952024251308953797859936306425595319193201948292290491901471821244594991312860431907781601132543 rfl
  have hInt17 : (8643934611670390774894309936006228853097056766068288299674446898590758871378126608966179761315882782995476492197342018357023803691529700471305787530058596729677138166069 : Int) * 1099511627776 ≤ (1663287691368 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2968922643716375207566745446802112677802525606905628599042345163356800409783674739759254493187479397585351895531420734255537482781897456180038546837539568092218398867456 rfl
  have hBridge18 : (rup q11EdgeS005G036082F03AtanPositive.hi) = N3.frac (1663287691368) 1099511627776 := root129_rup_cert (1663287691368 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G036082F03AtanValue.lo = N3.frac (831643845683) (549755813888) := by simp only [q11EdgeS005G036082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G036082F03AtanValue.hi = N3.frac (207910961421) (137438953472) := by simp only [q11EdgeS005G036082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1663287691366 : Int) * 549755813888 = (831643845683 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G036082F03AtanPositive.lo) = q11EdgeS005G036082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1663287691368 : Int) * 137438953472 = (207910961421 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G036082F03AtanPositive.hi) = q11EdgeS005G036082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G036082F03 : EV := ⟨⟨((1126318039739 : Rat) / 1099511627776), ((35197438763 : Rat) / 34359738368)⟩, ⟨((1337213507245 : Rat) / 1099511627776), ((2674427014891 : Rat) / 2199023255552)⟩, ⟨((831643845683 : Rat) / 549755813888), ((207910961421 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS005G036082F03AtU_exact : edge q11EdgeS005G036082F03U q11EdgeS005G036082Y = q11EdgeS005G036082F03 := by
  refine q11Edge082_exact q11EdgeS005G036082F03U q11EdgeS005G036082Y q11EdgeS005G036082F03LogArgument q11EdgeS005G036082F03AtanArgument q11EdgeS005G036082F03LogValue q11EdgeS005G036082F03AtanValue q11EdgeS005G036082F03
    q11EdgeS005G036082F03LogArgument_exact q11EdgeS005G036082F03AtanArgument_exact q11EdgeS005G036082F03LogValue_exact q11EdgeS005G036082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082F03U = N3.frac (2288097924584174176029429) (679239036534770486605000) := by simp only [q11EdgeS005G036082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 679239036534770486605000 ≤ (2288097924584174176029429 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G036082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (135847807306954097321 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 135847807306954097321 ≤ (26592393391690000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G036082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G036082F03LogValue.lo = N3.frac (1337213507245) (549755813888) := by simp only [q11EdgeS005G036082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G036082F03LogValue.hi = N3.frac (2674427014891) (1099511627776) := by simp only [q11EdgeS005G036082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (1337213507245 : Int) * (1099511627776 : Int) = (1337213507245 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082F03LogValue.lo) = N3.frac (1337213507245) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (2674427014891 : Int) * (2199023255552 : Int) = (2674427014891 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082F03LogValue.hi) = N3.frac (2674427014891) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G036082F03AtanValue.lo = N3.frac (831643845683) (549755813888) := by simp only [q11EdgeS005G036082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G036082F03AtanValue.hi = N3.frac (207910961421) (137438953472) := by simp only [q11EdgeS005G036082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((1337213507245 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (237701879469 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082F03LogValue.lo) - (1 : Rat)) = N3.frac (237701879469) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (746831218709347432149627153940480000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2288097924584174176029429 : Int) * (237701879469 : Int) * (746831218709347432149627153940480000 : Int) = (543885177082776421935449721154893201 : Int) * 679239036534770486605000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G036082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082F03LogValue.lo) - (1 : Rat))) = N3.frac (543885177082776421935449721154893201) (746831218709347432149627153940480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (583461889616677681366896214016 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (26592393391690000000 : Int) * (831643845683 : Int) * (583461889616677681366896214016 : Int) = (172776564892033338551361484375 : Int) * 135847807306954097321 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G036082Y * q11EdgeS005G036082F03AtanValue.lo) = N3.frac (172776564892033338551361484375) (583461889616677681366896214016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (746831218709347432149627153940480000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (583461889616677681366896214016 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (746831218709347432149627153940480000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((543885177082776421935449721154893201 : Int) * 583461889616677681366896214016 + (172776564892033338551361484375 : Int) * 746831218709347432149627153940480000) * (746831218709347432149627153940480000 : Int) = (765039180144579095281192421154893201 : Int) * 746831218709347432149627153940480000 * 583461889616677681366896214016 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G036082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G036082Y * q11EdgeS005G036082F03AtanValue.lo)) = N3.frac (765039180144579095281192421154893201) (746831218709347432149627153940480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((2674427014891 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (475403759339 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082F03LogValue.hi) - (1 : Rat)) = N3.frac (475403759339) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (1493662437418694864299254307880960000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (2288097924584174176029429 : Int) * (475403759339 : Int) * (1493662437418694864299254307880960000 : Int) = (1087770355083080111629153286897587431 : Int) * 679239036534770486605000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G036082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082F03LogValue.hi) - (1 : Rat))) = N3.frac (1087770355083080111629153286897587431) (1493662437418694864299254307880960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (145865472404169420341724053504 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (26592393391690000000 : Int) * (207910961421 : Int) * (145865472404169420341724053504 : Int) = (43194141223060272906183515625 : Int) * 135847807306954097321 * 137438953472 := by decide +kernel
  have hBridge72 : (q11EdgeS005G036082Y * q11EdgeS005G036082F03AtanValue.hi) = N3.frac (43194141223060272906183515625) (145865472404169420341724053504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1493662437418694864299254307880960000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (145865472404169420341724053504 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1493662437418694864299254307880960000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((1087770355083080111629153286897587431 : Int) * 145865472404169420341724053504 + (43194141223060272906183515625 : Int) * 1493662437418694864299254307880960000) * (1493662437418694864299254307880960000 : Int) = (1530078361207217306188472486897587431 : Int) * 1493662437418694864299254307880960000 * 145865472404169420341724053504 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G036082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G036082Y * q11EdgeS005G036082F03AtanValue.hi)) = N3.frac (1530078361207217306188472486897587431) (1493662437418694864299254307880960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (746831218709347432149627153940480000 : Nat) := by decide +kernel
  have hInt79 : (1126318039739 : Int) * 746831218709347432149627153940480000 ≤ (765039180144579095281192421154893201 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (765039180144579095281192421154893201 : Int) * 1099511627776 < ((1126318039739 : Int)+1) * 746831218709347432149627153940480000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G036082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G036082Y * q11EdgeS005G036082F03AtanValue.lo))) = N3.frac (1126318039739) 1099511627776 := root129_rdn_cert (1126318039739 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1493662437418694864299254307880960000 : Nat) := by decide +kernel
  have hInt83 : ((1126318040416 : Int)-1) * 1493662437418694864299254307880960000 < (1530078361207217306188472486897587431 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (1530078361207217306188472486897587431 : Int) * 1099511627776 ≤ (1126318040416 : Int) * 1493662437418694864299254307880960000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G036082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G036082Y * q11EdgeS005G036082F03AtanValue.hi))) = N3.frac (1126318040416) 1099511627776 := root129_rup_cert (1126318040416 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G036082F03.g.lo = N3.frac (1126318039739) (1099511627776) := by simp only [q11EdgeS005G036082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1126318039739 : Int) * 1099511627776 = (1126318039739 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G036082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G036082Y * q11EdgeS005G036082F03AtanValue.lo))) = q11EdgeS005G036082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G036082F03.g.hi = N3.frac (35197438763) (34359738368) := by simp only [q11EdgeS005G036082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1126318040416 : Int) * 34359738368 = (35197438763 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G036082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G036082Y * q11EdgeS005G036082F03AtanValue.hi))) = q11EdgeS005G036082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G036082F03.l.lo = N3.frac (1337213507245) (1099511627776) := by simp only [q11EdgeS005G036082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1337213507245 : Int) * 1099511627776 = (1337213507245 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082F03LogValue.lo) = q11EdgeS005G036082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G036082F03.l.hi = N3.frac (2674427014891) (2199023255552) := by simp only [q11EdgeS005G036082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (2674427014891 : Int) * 2199023255552 = (2674427014891 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082F03LogValue.hi) = q11EdgeS005G036082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G036082F03.a.lo = N3.frac (831643845683) (549755813888) := by simp only [q11EdgeS005G036082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (831643845683 : Int) * 549755813888 = (831643845683 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G036082F03AtanValue.lo = q11EdgeS005G036082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G036082F03.a.hi = N3.frac (207910961421) (137438953472) := by simp only [q11EdgeS005G036082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (207910961421 : Int) * 137438953472 = (207910961421 : Int) * 137438953472 := by decide +kernel
  have hBridge115 : q11EdgeS005G036082F03AtanValue.hi = q11EdgeS005G036082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G036082F03_exact : edge (q11EdgeS005G036082X + frequencyEdge 3) q11EdgeS005G036082Y = q11EdgeS005G036082F03 := by
  rw [q11EdgeS005G036082F03U_exact]
  exact q11EdgeS005G036082F03AtU_exact

end Li2Lean.P0.Q11Data
end
