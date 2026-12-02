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

def q11EdgeS005G036082E0U : Rat := ((-89238703287522527088071 : Rat) / 679239036534770486605000)
def q11EdgeS005G036082E0LogArgument : Rat := ((25642430821898433427939251706936521958590501041 : Rat) / 461365668752683275891641698903748484426025000000)
def q11EdgeS005G036082E0AtanArgument : Rat := ((-89238703287522527088071 : Rat) / 132961966958450000000000)
theorem q11EdgeS005G036082E0U_exact : q11EdgeS005G036082X = q11EdgeS005G036082E0U := by
  have hBridge1 : q11EdgeS005G036082X = N3.frac (-89238703287522527088071) (679239036534770486605000) := by simp only [q11EdgeS005G036082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082E0U = N3.frac (-89238703287522527088071) (679239036534770486605000) := by simp only [q11EdgeS005G036082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-89238703287522527088071 : Int) * 679239036534770486605000 = (-89238703287522527088071 : Int) * 679239036534770486605000 := by decide +kernel
  have hBridge6 : q11EdgeS005G036082X = q11EdgeS005G036082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS005G036082E0LogArgument_exact : q11EdgeS005G036082E0U ^ 2 + q11EdgeS005G036082Y ^ 2 = q11EdgeS005G036082E0LogArgument := by
  have hBridge1 : q11EdgeS005G036082E0U = N3.frac (-89238703287522527088071) (679239036534770486605000) := by simp only [q11EdgeS005G036082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (461365668752683275891641698903748484426025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-89238703287522527088071 : Int) * (-89238703287522527088071 : Int) * (461365668752683275891641698903748484426025000000 : Int) = (7963546164438483883912849206936521958590501041 : Int) * 679239036534770486605000 * 679239036534770486605000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082E0U * q11EdgeS005G036082E0U) = N3.frac (7963546164438483883912849206936521958590501041) (461365668752683275891641698903748484426025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082E0U ^ 2) = (q11EdgeS005G036082E0U * q11EdgeS005G036082E0U) := pow_two q11EdgeS005G036082E0U
  have hBridge8 : (q11EdgeS005G036082E0U ^ 2) = N3.frac (7963546164438483883912849206936521958590501041) (461365668752683275891641698903748484426025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((7963546164438483883912849206936521958590501041 : Int) * 18454626750107331035665667956149939377041 + (707155386298397981761056100000000000000 : Int) * 461365668752683275891641698903748484426025000000) * (461365668752683275891641698903748484426025000000 : Int) = (25642430821898433427939251706936521958590501041 : Int) * 461365668752683275891641698903748484426025000000 * 18454626750107331035665667956149939377041 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G036082E0U ^ 2) + (q11EdgeS005G036082Y ^ 2)) = N3.frac (25642430821898433427939251706936521958590501041) (461365668752683275891641698903748484426025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G036082E0LogArgument = N3.frac (25642430821898433427939251706936521958590501041) (461365668752683275891641698903748484426025000000) := by simp only [q11EdgeS005G036082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (461365668752683275891641698903748484426025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (461365668752683275891641698903748484426025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (25642430821898433427939251706936521958590501041 : Int) * 461365668752683275891641698903748484426025000000 = (25642430821898433427939251706936521958590501041 : Int) * 461365668752683275891641698903748484426025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G036082E0U ^ 2) + (q11EdgeS005G036082Y ^ 2)) = q11EdgeS005G036082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G036082E0AtanArgument_exact : q11EdgeS005G036082E0U / q11EdgeS005G036082Y = q11EdgeS005G036082E0AtanArgument := by
  have hBridge1 : q11EdgeS005G036082E0U = N3.frac (-89238703287522527088071) (679239036534770486605000) := by simp only [q11EdgeS005G036082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082Y = N3.frac (26592393391690000000) (135847807306954097321) := by simp only [q11EdgeS005G036082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (132961966958450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (26592393391690000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-89238703287522527088071 : Int) * 135847807306954097321 * (132961966958450000000000 : Int) = (-89238703287522527088071 : Int) * 679239036534770486605000 * (26592393391690000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082E0U / q11EdgeS005G036082Y) = N3.frac (-89238703287522527088071) (132961966958450000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G036082E0AtanArgument = N3.frac (-89238703287522527088071) (132961966958450000000000) := by simp only [q11EdgeS005G036082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (132961966958450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (132961966958450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-89238703287522527088071 : Int) * 132961966958450000000000 = (-89238703287522527088071 : Int) * 132961966958450000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G036082E0U / q11EdgeS005G036082Y) = q11EdgeS005G036082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G036082E0LogK : Int := -4
def q11EdgeS005G036082E0LogDown : Rat := ((488881644433 : Rat) / 549755813888)
def q11EdgeS005G036082E0LogUp : Rat := ((977763288867 : Rat) / 1099511627776)
def q11EdgeS005G036082E0LogY : Rat := ((-60874169455 : Rat) / 1038637458321)
theorem q11EdgeS005G036082E0LogK_exact : logRed q11EdgeS005G036082E0LogArgument = q11EdgeS005G036082E0LogK := by
  have hBridge1 : q11EdgeS005G036082E0LogArgument = N3.frac (25642430821898433427939251706936521958590501041) (461365668752683275891641698903748484426025000000) := by simp only [q11EdgeS005G036082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (461365668752683275891641698903748484426025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-161642022259283934005529302277005475811112123439 : Int) * 25642430821898433427939251706936521958590501041 + (8983967933507728156731628240471372610233890898 : Int) * 461365668752683275891641698903748484426025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G036082E0LogArgument.num = (25642430821898433427939251706936521958590501041 : Int) ∧ q11EdgeS005G036082E0LogArgument.den = (461365668752683275891641698903748484426025000000 : Nat) := N3.canonical hInt2 (-161642022259283934005529302277005475811112123439) (8983967933507728156731628240471372610233890898) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 154 ≤ 25642430821898433427939251706936521958590501041 := by decide +kernel
  have hInt6 : (25642430821898433427939251706936521958590501041 : Nat) < 2 ^ (154 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 25642430821898433427939251706936521958590501041 = 154 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 158 ≤ 461365668752683275891641698903748484426025000000 := by decide +kernel
  have hInt9 : (461365668752683275891641698903748484426025000000 : Nat) < 2 ^ (158 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 461365668752683275891641698903748484426025000000 = 158 := N3.log2 hInt8 hInt9
  have hInt11 : (-4 : Int) < 0 := by decide +kernel
  have hInt12 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge13 : ((2 : Rat) ^ 4) = 16 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 16) = N3.frac (1) (16) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-4 : Int) = ((1 : Rat) / 16) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 4 = ((1 : Rat) / 16); rw [hBridge13]
  have hBridge16 : pow2z (-4 : Int) = ((1 : Rat) / 16) := hBridge15
  have hBridge17 : pow2z (-4 : Int) = N3.frac (1) (16) := hBridge16.trans hBridge14
  have hInt18 : (461365668752683275891641698903748484426025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (28835354297042704743227606181484280276626562500 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (25642430821898433427939251706936521958590501041 : Int) * 16 * (28835354297042704743227606181484280276626562500 : Int) = (25642430821898433427939251706936521958590501041 : Int) * 461365668752683275891641698903748484426025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G036082E0LogArgument / pow2z (-4 : Int)) = N3.frac (25642430821898433427939251706936521958590501041) (28835354297042704743227606181484280276626562500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (28835354297042704743227606181484280276626562500 : Int) := by decide +kernel
  have hInt41 : 0 < (3 : Int) := by decide +kernel
  have hInt42 : (25642430821898433427939251706936521958590501041 : Int) * 3 ≤ (4 : Int) * 28835354297042704743227606181484280276626562500 := by decide +kernel
  have hBridge43 : (q11EdgeS005G036082E0LogArgument / pow2z (-4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : 0 < (28835354297042704743227606181484280276626562500 : Int) := by decide +kernel
  have hInt46 : (2 : Int) * 28835354297042704743227606181484280276626562500 ≤ (25642430821898433427939251706936521958590501041 : Int) * 3 := by decide +kernel
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G036082E0LogArgument / pow2z (-4 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (154 : Int) - 158 = -4 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G036082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G036082E0LogArgument.den : Int) = -4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 25642430821898433427939251706936521958590501041 : Int) - (Nat.log2 461365668752683275891641698903748484426025000000 : Int)) = -4
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS005G036082E0LogArgument (-4) he hBridge43 hBridge47
theorem q11EdgeS005G036082E0LogDown_exact : rdn (q11EdgeS005G036082E0LogArgument / pow2z q11EdgeS005G036082E0LogK) = q11EdgeS005G036082E0LogDown := by
  have hInt1 : (-4 : Int) < 0 := by decide +kernel
  have hInt2 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge3 : ((2 : Rat) ^ 4) = 16 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 16) = N3.frac (1) (16) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-4 : Int) = ((1 : Rat) / 16) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 4 = ((1 : Rat) / 16); rw [hBridge3]
  have hBridge6 : pow2z (-4 : Int) = ((1 : Rat) / 16) := hBridge5
  have hBridge7 : pow2z (-4 : Int) = N3.frac (1) (16) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS005G036082E0LogK = pow2z (-4 : Int) := by simp only [q11EdgeS005G036082E0LogK]
  have hBridge9 : pow2z q11EdgeS005G036082E0LogK = N3.frac (1) (16) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G036082E0LogArgument = N3.frac (25642430821898433427939251706936521958590501041) (461365668752683275891641698903748484426025000000) := by simp only [q11EdgeS005G036082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (461365668752683275891641698903748484426025000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (28835354297042704743227606181484280276626562500 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (25642430821898433427939251706936521958590501041 : Int) * 16 * (28835354297042704743227606181484280276626562500 : Int) = (25642430821898433427939251706936521958590501041 : Int) * 461365668752683275891641698903748484426025000000 * (1 : Int) := by decide +kernel
  have hBridge16 : (q11EdgeS005G036082E0LogArgument / pow2z q11EdgeS005G036082E0LogK) = N3.frac (25642430821898433427939251706936521958590501041) (28835354297042704743227606181484280276626562500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (28835354297042704743227606181484280276626562500 : Nat) := by decide +kernel
  have hInt18 : (977763288866 : Int) * 28835354297042704743227606181484280276626562500 ≤ (25642430821898433427939251706936521958590501041 : Int) * 1099511627776 := by decide +kernel
  have hInt19 : (25642430821898433427939251706936521958590501041 : Int) * 1099511627776 < ((977763288866 : Int)+1) * 28835354297042704743227606181484280276626562500 := by decide +kernel
  have hBridge20 : (rdn (q11EdgeS005G036082E0LogArgument / pow2z q11EdgeS005G036082E0LogK)) = N3.frac (977763288866) 1099511627776 := root129_rdn_cert (977763288866 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G036082E0LogDown = N3.frac (488881644433) (549755813888) := by simp only [q11EdgeS005G036082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (977763288866 : Int) * 549755813888 = (488881644433 : Int) * 1099511627776 := by decide +kernel
  have hBridge25 : (rdn (q11EdgeS005G036082E0LogArgument / pow2z q11EdgeS005G036082E0LogK)) = q11EdgeS005G036082E0LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS005G036082E0LogUp_exact : rup (q11EdgeS005G036082E0LogArgument / pow2z q11EdgeS005G036082E0LogK) = q11EdgeS005G036082E0LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) * 1 * (16 : Int) = (1 : Int) * 1 * (16 : Int) := by decide +kernel
  have hBridge8 : ((1 : Rat) / (16 : Rat)) = N3.frac (1) (16) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-4 : Int) < 0 := by decide +kernel
  have hInt10 : (-(-4 : Int)).toNat = 4 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 4 = 16 := by decide +kernel
  have hBridge12 : (2 : Rat) ^ 4 = 16 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-4 : Int) = ((1 : Rat) / (16 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-4 : Int) = N3.frac (1) (16) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS005G036082E0LogK = pow2z (-4 : Int) := by simp only [q11EdgeS005G036082E0LogK]
  have hBridge16 : pow2z q11EdgeS005G036082E0LogK = N3.frac (1) (16) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS005G036082E0LogArgument = N3.frac (25642430821898433427939251706936521958590501041) (461365668752683275891641698903748484426025000000) := by simp only [q11EdgeS005G036082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (461365668752683275891641698903748484426025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (28835354297042704743227606181484280276626562500 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (25642430821898433427939251706936521958590501041 : Int) * 16 * (28835354297042704743227606181484280276626562500 : Int) = (25642430821898433427939251706936521958590501041 : Int) * 461365668752683275891641698903748484426025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G036082E0LogArgument / pow2z q11EdgeS005G036082E0LogK) = N3.frac (25642430821898433427939251706936521958590501041) (28835354297042704743227606181484280276626562500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (28835354297042704743227606181484280276626562500 : Nat) := by decide +kernel
  have hInt25 : ((977763288867 : Int)-1) * 28835354297042704743227606181484280276626562500 < (25642430821898433427939251706936521958590501041 : Int) * 1099511627776 := by decide +kernel
  have hInt26 : (25642430821898433427939251706936521958590501041 : Int) * 1099511627776 ≤ (977763288867 : Int) * 28835354297042704743227606181484280276626562500 := by decide +kernel
  have hBridge27 : (rup (q11EdgeS005G036082E0LogArgument / pow2z q11EdgeS005G036082E0LogK)) = N3.frac (977763288867) 1099511627776 := root129_rup_cert (977763288867 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS005G036082E0LogUp = N3.frac (977763288867) (1099511627776) := by simp only [q11EdgeS005G036082E0LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt29 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (977763288867 : Int) * 1099511627776 = (977763288867 : Int) * 1099511627776 := by decide +kernel
  have hBridge32 : (rup (q11EdgeS005G036082E0LogArgument / pow2z q11EdgeS005G036082E0LogK)) = q11EdgeS005G036082E0LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS005G036082E0LogY_exact : logCoordinate q11EdgeS005G036082E0LogDown = q11EdgeS005G036082E0LogY := by
  have hBridge1 : q11EdgeS005G036082E0LogDown = N3.frac (488881644433) (549755813888) := by simp only [q11EdgeS005G036082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((488881644433 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-60874169455 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G036082E0LogDown - (1 : Rat)) = N3.frac (-60874169455) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((488881644433 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1038637458321 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G036082E0LogDown + (1 : Rat)) = N3.frac (1038637458321) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1038637458321 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1038637458321 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-60874169455 : Int) * 549755813888 * (1038637458321 : Int) = (-60874169455 : Int) * 549755813888 * (1038637458321 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G036082E0LogDown - (1 : Rat)) / (q11EdgeS005G036082E0LogDown + (1 : Rat))) = N3.frac (-60874169455) (1038637458321) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G036082E0LogDown = ((q11EdgeS005G036082E0LogDown - (1 : Rat)) / (q11EdgeS005G036082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G036082E0LogDown = N3.frac (-60874169455) (1038637458321) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G036082E0LogY = N3.frac (-60874169455) (1038637458321) := by simp only [q11EdgeS005G036082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1038637458321 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1038637458321 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-60874169455 : Int) * 1038637458321 = (-60874169455 : Int) * 1038637458321 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G036082E0LogDown = q11EdgeS005G036082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G036082E0LogH0 : Rat := ((3412829722743724904574565807045527904489607693177040418317295548880316237532415721628560389680479304143958524413685286044 : Rat) / 3408918344103687798611599002336557571784921201661279416972929098584516256058376225227462350822671484916959854249209419469)
def q11EdgeS005G036082E0LogH1 : Rat := ((1055513426221277757665287893791263186656398423638082616158587143417674973655920297352930810685423 : Rat) / 3160011301272717472494128287413163689941426879913336669169817510296544467588336783613308986104109)
def q11EdgeS005G036082E0LogH2 : Rat := ((2936485201269307165394667131977885291316407736684254217070586615588093024 : Rat) / 14646392808797010518255751526854789552427100545959581066311492166500535745)
def q11EdgeS005G036082E0LogH3 : Rat := ((388952615468051918387928992343353451357474799127 : Rat) / 2715393102843430679410874489716128880837404932589)
def q11EdgeS005G036082E0LogH4 : Rat := ((40066654709306739489908 : Rat) / 359589256609169004046347)
def q11EdgeS005G036082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G036082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G036082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G036082E0LogP1 : Rat := ((3705664506836054997025 : Rat) / 1078767769827507012139041)
def q11EdgeS005G036082E0LogP2 : Rat := ((13731949437224502691777944147350472758850625 : Rat) / 1163739901218613148318946209878340948930316399681)
def q11EdgeS005G036082E0LogP3 : Rat := ((50885997639190179724309167682718594430866374082449452826794390625 : Rat) / 1255405097896886615850492988016124818779465761082249805683842185700045921)
def q11EdgeS005G036082E0LogP4 : Rat := ((188566435346490336192980650785069081475826313877061422831048153486780118344271062890625 : Rat) / 1354290557688307488211769266034213009974897234248572858215636075841376200395001478691418136901761)
def q11EdgeS005G036082E0LogP5 : Rat := ((698763946644084961044960396829025217800985163182733213624776481233555455815866461415831514067065072275390625 : Rat) / 1460965004615866199404971001001381816479251943569119750131255327964792681167875525097483864638287779250125651821089751201)
def q11EdgeS005G036082E0LogP6 : Rat := ((2589384755735668544325400123545285305646163588941125089443458965139192739283517792646772101501373035704481030999339368965087890625 : Rat) / 1576041959825491467743985375928155811297259101729084475106098336705038394642222899527366261512956162031743777411267027929606899924019061508738241)
theorem q11EdgeS005G036082E0LogH6_exact : hsum (q11EdgeS005G036082E0LogY ^ 2) 6 0 = q11EdgeS005G036082E0LogH6 := by
  have hBridge1 : q11EdgeS005G036082E0LogY = N3.frac (-60874169455) (1038637458321) := by simp only [q11EdgeS005G036082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1038637458321 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1038637458321 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1078767769827507012139041 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-60874169455 : Int) * (-60874169455 : Int) * (1078767769827507012139041 : Int) = (3705664506836054997025 : Int) * 1038637458321 * 1038637458321 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082E0LogY * q11EdgeS005G036082E0LogY) = N3.frac (3705664506836054997025) (1078767769827507012139041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082E0LogY ^ 2) = (q11EdgeS005G036082E0LogY * q11EdgeS005G036082E0LogY) := pow_two q11EdgeS005G036082E0LogY
  have hBridge8 : (q11EdgeS005G036082E0LogY ^ 2) = N3.frac (3705664506836054997025) (1078767769827507012139041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082E0LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G036082E0LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G036082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G036082E0LogH5_exact : hsum (q11EdgeS005G036082E0LogY ^ 2) 5 1 = q11EdgeS005G036082E0LogH5 := by
  have hBridge1 : q11EdgeS005G036082E0LogY = N3.frac (-60874169455) (1038637458321) := by simp only [q11EdgeS005G036082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1038637458321 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1038637458321 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1078767769827507012139041 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-60874169455 : Int) * (-60874169455 : Int) * (1078767769827507012139041 : Int) = (3705664506836054997025 : Int) * 1038637458321 * 1038637458321 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082E0LogY * q11EdgeS005G036082E0LogY) = N3.frac (3705664506836054997025) (1078767769827507012139041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082E0LogY ^ 2) = (q11EdgeS005G036082E0LogY * q11EdgeS005G036082E0LogY) := pow_two q11EdgeS005G036082E0LogY
  have hBridge8 : (q11EdgeS005G036082E0LogY ^ 2) = N3.frac (3705664506836054997025) (1078767769827507012139041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082E0LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G036082E0LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G036082E0LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G036082E0LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1078767769827507012139041 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3705664506836054997025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1078767769827507012139041 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G036082E0LogY ^ 2) * q11EdgeS005G036082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G036082E0LogY ^ 2) * q11EdgeS005G036082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G036082E0LogY ^ 2) * q11EdgeS005G036082E0LogH6)) = q11EdgeS005G036082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G036082E0LogY ^ 2) 5 0 q11EdgeS005G036082E0LogH6 q11EdgeS005G036082E0LogH5 q11EdgeS005G036082E0LogH6_exact hBridge32
theorem q11EdgeS005G036082E0LogH4_exact : hsum (q11EdgeS005G036082E0LogY ^ 2) 4 2 = q11EdgeS005G036082E0LogH4 := by
  have hBridge1 : q11EdgeS005G036082E0LogY = N3.frac (-60874169455) (1038637458321) := by simp only [q11EdgeS005G036082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1038637458321 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1038637458321 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1078767769827507012139041 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-60874169455 : Int) * (-60874169455 : Int) * (1078767769827507012139041 : Int) = (3705664506836054997025 : Int) * 1038637458321 * 1038637458321 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082E0LogY * q11EdgeS005G036082E0LogY) = N3.frac (3705664506836054997025) (1078767769827507012139041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082E0LogY ^ 2) = (q11EdgeS005G036082E0LogY * q11EdgeS005G036082E0LogY) := pow_two q11EdgeS005G036082E0LogY
  have hBridge8 : (q11EdgeS005G036082E0LogY ^ 2) = N3.frac (3705664506836054997025) (1078767769827507012139041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082E0LogH4 = N3.frac (40066654709306739489908) (359589256609169004046347) := by simp only [q11EdgeS005G036082E0LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G036082E0LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G036082E0LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1078767769827507012139041 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1078767769827507012139041 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3705664506836054997025 : Int) * (1 : Int) * (1078767769827507012139041 : Int) = (336878591530550454275 : Int) * 1078767769827507012139041 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G036082E0LogY ^ 2) * q11EdgeS005G036082E0LogH5) = N3.frac (336878591530550454275) (1078767769827507012139041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1078767769827507012139041 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (359589256609169004046347 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1078767769827507012139041 + (336878591530550454275 : Int) * 9) * (359589256609169004046347 : Int) = (40066654709306739489908 : Int) * 9 * 1078767769827507012139041 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G036082E0LogY ^ 2) * q11EdgeS005G036082E0LogH5)) = N3.frac (40066654709306739489908) (359589256609169004046347) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (359589256609169004046347 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (359589256609169004046347 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (40066654709306739489908 : Int) * 359589256609169004046347 = (40066654709306739489908 : Int) * 359589256609169004046347 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G036082E0LogY ^ 2) * q11EdgeS005G036082E0LogH5)) = q11EdgeS005G036082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G036082E0LogY ^ 2) 4 1 q11EdgeS005G036082E0LogH5 q11EdgeS005G036082E0LogH4 q11EdgeS005G036082E0LogH5_exact hBridge32
theorem q11EdgeS005G036082E0LogH3_exact : hsum (q11EdgeS005G036082E0LogY ^ 2) 3 3 = q11EdgeS005G036082E0LogH3 := by
  have hBridge1 : q11EdgeS005G036082E0LogY = N3.frac (-60874169455) (1038637458321) := by simp only [q11EdgeS005G036082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1038637458321 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1038637458321 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1078767769827507012139041 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-60874169455 : Int) * (-60874169455 : Int) * (1078767769827507012139041 : Int) = (3705664506836054997025 : Int) * 1038637458321 * 1038637458321 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082E0LogY * q11EdgeS005G036082E0LogY) = N3.frac (3705664506836054997025) (1078767769827507012139041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082E0LogY ^ 2) = (q11EdgeS005G036082E0LogY * q11EdgeS005G036082E0LogY) := pow_two q11EdgeS005G036082E0LogY
  have hBridge8 : (q11EdgeS005G036082E0LogY ^ 2) = N3.frac (3705664506836054997025) (1078767769827507012139041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082E0LogH3 = N3.frac (388952615468051918387928992343353451357474799127) (2715393102843430679410874489716128880837404932589) := by simp only [q11EdgeS005G036082E0LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G036082E0LogH4 = N3.frac (40066654709306739489908) (359589256609169004046347) := by simp only [q11EdgeS005G036082E0LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1078767769827507012139041 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (359589256609169004046347 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (387913300406204382772982069959446982976772133227 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3705664506836054997025 : Int) * (40066654709306739489908 : Int) * (387913300406204382772982069959446982976772133227 : Int) = (148473580263933659278131769129495482957523700 : Int) * 1078767769827507012139041 * 359589256609169004046347 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G036082E0LogY ^ 2) * q11EdgeS005G036082E0LogH4) = N3.frac (148473580263933659278131769129495482957523700) (387913300406204382772982069959446982976772133227) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (387913300406204382772982069959446982976772133227 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2715393102843430679410874489716128880837404932589 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 387913300406204382772982069959446982976772133227 + (148473580263933659278131769129495482957523700 : Int) * 7) * (2715393102843430679410874489716128880837404932589 : Int) = (388952615468051918387928992343353451357474799127 : Int) * 7 * 387913300406204382772982069959446982976772133227 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G036082E0LogY ^ 2) * q11EdgeS005G036082E0LogH4)) = N3.frac (388952615468051918387928992343353451357474799127) (2715393102843430679410874489716128880837404932589) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2715393102843430679410874489716128880837404932589 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2715393102843430679410874489716128880837404932589 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (388952615468051918387928992343353451357474799127 : Int) * 2715393102843430679410874489716128880837404932589 = (388952615468051918387928992343353451357474799127 : Int) * 2715393102843430679410874489716128880837404932589 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G036082E0LogY ^ 2) * q11EdgeS005G036082E0LogH4)) = q11EdgeS005G036082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G036082E0LogY ^ 2) 3 2 q11EdgeS005G036082E0LogH4 q11EdgeS005G036082E0LogH3 q11EdgeS005G036082E0LogH4_exact hBridge32
theorem q11EdgeS005G036082E0LogH2_exact : hsum (q11EdgeS005G036082E0LogY ^ 2) 2 4 = q11EdgeS005G036082E0LogH2 := by
  have hBridge1 : q11EdgeS005G036082E0LogY = N3.frac (-60874169455) (1038637458321) := by simp only [q11EdgeS005G036082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1038637458321 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1038637458321 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1078767769827507012139041 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-60874169455 : Int) * (-60874169455 : Int) * (1078767769827507012139041 : Int) = (3705664506836054997025 : Int) * 1038637458321 * 1038637458321 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082E0LogY * q11EdgeS005G036082E0LogY) = N3.frac (3705664506836054997025) (1078767769827507012139041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082E0LogY ^ 2) = (q11EdgeS005G036082E0LogY * q11EdgeS005G036082E0LogY) := pow_two q11EdgeS005G036082E0LogY
  have hBridge8 : (q11EdgeS005G036082E0LogY ^ 2) = N3.frac (3705664506836054997025) (1078767769827507012139041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082E0LogH2 = N3.frac (2936485201269307165394667131977885291316407736684254217070586615588093024) (14646392808797010518255751526854789552427100545959581066311492166500535745) := by simp only [q11EdgeS005G036082E0LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G036082E0LogH3 = N3.frac (388952615468051918387928992343353451357474799127) (2715393102843430679410874489716128880837404932589) := by simp only [q11EdgeS005G036082E0LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1078767769827507012139041 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2715393102843430679410874489716128880837404932589 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2929278561759402103651150305370957910485420109191916213262298433300107149 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3705664506836054997025 : Int) * (388952615468051918387928992343353451357474799127 : Int) * (2929278561759402103651150305370957910485420109191916213262298433300107149 : Int) = (1441327901981012348703365321385476166197525498467600761657636457597175 : Int) * 1078767769827507012139041 * 2715393102843430679410874489716128880837404932589 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G036082E0LogY ^ 2) * q11EdgeS005G036082E0LogH3) = N3.frac (1441327901981012348703365321385476166197525498467600761657636457597175) (2929278561759402103651150305370957910485420109191916213262298433300107149) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2929278561759402103651150305370957910485420109191916213262298433300107149 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (14646392808797010518255751526854789552427100545959581066311492166500535745 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2929278561759402103651150305370957910485420109191916213262298433300107149 + (1441327901981012348703365321385476166197525498467600761657636457597175 : Int) * 5) * (14646392808797010518255751526854789552427100545959581066311492166500535745 : Int) = (2936485201269307165394667131977885291316407736684254217070586615588093024 : Int) * 5 * 2929278561759402103651150305370957910485420109191916213262298433300107149 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G036082E0LogY ^ 2) * q11EdgeS005G036082E0LogH3)) = N3.frac (2936485201269307165394667131977885291316407736684254217070586615588093024) (14646392808797010518255751526854789552427100545959581066311492166500535745) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14646392808797010518255751526854789552427100545959581066311492166500535745 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (14646392808797010518255751526854789552427100545959581066311492166500535745 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2936485201269307165394667131977885291316407736684254217070586615588093024 : Int) * 14646392808797010518255751526854789552427100545959581066311492166500535745 = (2936485201269307165394667131977885291316407736684254217070586615588093024 : Int) * 14646392808797010518255751526854789552427100545959581066311492166500535745 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G036082E0LogY ^ 2) * q11EdgeS005G036082E0LogH3)) = q11EdgeS005G036082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G036082E0LogY ^ 2) 2 3 q11EdgeS005G036082E0LogH3 q11EdgeS005G036082E0LogH2 q11EdgeS005G036082E0LogH3_exact hBridge32
theorem q11EdgeS005G036082E0LogH1_exact : hsum (q11EdgeS005G036082E0LogY ^ 2) 1 5 = q11EdgeS005G036082E0LogH1 := by
  have hBridge1 : q11EdgeS005G036082E0LogY = N3.frac (-60874169455) (1038637458321) := by simp only [q11EdgeS005G036082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1038637458321 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1038637458321 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1078767769827507012139041 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-60874169455 : Int) * (-60874169455 : Int) * (1078767769827507012139041 : Int) = (3705664506836054997025 : Int) * 1038637458321 * 1038637458321 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082E0LogY * q11EdgeS005G036082E0LogY) = N3.frac (3705664506836054997025) (1078767769827507012139041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082E0LogY ^ 2) = (q11EdgeS005G036082E0LogY * q11EdgeS005G036082E0LogY) := pow_two q11EdgeS005G036082E0LogY
  have hBridge8 : (q11EdgeS005G036082E0LogY ^ 2) = N3.frac (3705664506836054997025) (1078767769827507012139041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082E0LogH1 = N3.frac (1055513426221277757665287893791263186656398423638082616158587143417674973655920297352930810685423) (3160011301272717472494128287413163689941426879913336669169817510296544467588336783613308986104109) := by simp only [q11EdgeS005G036082E0LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G036082E0LogH2 = N3.frac (2936485201269307165394667131977885291316407736684254217070586615588093024) (14646392808797010518255751526854789552427100545959581066311492166500535745) := by simp only [q11EdgeS005G036082E0LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1078767769827507012139041 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (14646392808797010518255751526854789552427100545959581066311492166500535745 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3160011301272717472494128287413163689941426879913336669169817510296544467588336783613308986104109 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3705664506836054997025 : Int) * (2936485201269307165394667131977885291316407736684254217070586615588093024 : Int) * (3160011301272717472494128287413163689941426879913336669169817510296544467588336783613308986104109 : Int) = (2176325797038600167245131320208623342589463666970393101981306652160151126474702815161148650720 : Int) * 1078767769827507012139041 * 14646392808797010518255751526854789552427100545959581066311492166500535745 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G036082E0LogY ^ 2) * q11EdgeS005G036082E0LogH2) = N3.frac (2176325797038600167245131320208623342589463666970393101981306652160151126474702815161148650720) (3160011301272717472494128287413163689941426879913336669169817510296544467588336783613308986104109) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3160011301272717472494128287413163689941426879913336669169817510296544467588336783613308986104109 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3160011301272717472494128287413163689941426879913336669169817510296544467588336783613308986104109 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3160011301272717472494128287413163689941426879913336669169817510296544467588336783613308986104109 + (2176325797038600167245131320208623342589463666970393101981306652160151126474702815161148650720 : Int) * 3) * (3160011301272717472494128287413163689941426879913336669169817510296544467588336783613308986104109 : Int) = (1055513426221277757665287893791263186656398423638082616158587143417674973655920297352930810685423 : Int) * 3 * 3160011301272717472494128287413163689941426879913336669169817510296544467588336783613308986104109 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G036082E0LogY ^ 2) * q11EdgeS005G036082E0LogH2)) = N3.frac (1055513426221277757665287893791263186656398423638082616158587143417674973655920297352930810685423) (3160011301272717472494128287413163689941426879913336669169817510296544467588336783613308986104109) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3160011301272717472494128287413163689941426879913336669169817510296544467588336783613308986104109 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3160011301272717472494128287413163689941426879913336669169817510296544467588336783613308986104109 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1055513426221277757665287893791263186656398423638082616158587143417674973655920297352930810685423 : Int) * 3160011301272717472494128287413163689941426879913336669169817510296544467588336783613308986104109 = (1055513426221277757665287893791263186656398423638082616158587143417674973655920297352930810685423 : Int) * 3160011301272717472494128287413163689941426879913336669169817510296544467588336783613308986104109 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G036082E0LogY ^ 2) * q11EdgeS005G036082E0LogH2)) = q11EdgeS005G036082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G036082E0LogY ^ 2) 1 4 q11EdgeS005G036082E0LogH2 q11EdgeS005G036082E0LogH1 q11EdgeS005G036082E0LogH2_exact hBridge32
theorem q11EdgeS005G036082E0LogH0_exact : hsum (q11EdgeS005G036082E0LogY ^ 2) 0 6 = q11EdgeS005G036082E0LogH0 := by
  have hBridge1 : q11EdgeS005G036082E0LogY = N3.frac (-60874169455) (1038637458321) := by simp only [q11EdgeS005G036082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1038637458321 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1038637458321 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1078767769827507012139041 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-60874169455 : Int) * (-60874169455 : Int) * (1078767769827507012139041 : Int) = (3705664506836054997025 : Int) * 1038637458321 * 1038637458321 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082E0LogY * q11EdgeS005G036082E0LogY) = N3.frac (3705664506836054997025) (1078767769827507012139041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082E0LogY ^ 2) = (q11EdgeS005G036082E0LogY * q11EdgeS005G036082E0LogY) := pow_two q11EdgeS005G036082E0LogY
  have hBridge8 : (q11EdgeS005G036082E0LogY ^ 2) = N3.frac (3705664506836054997025) (1078767769827507012139041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082E0LogH0 = N3.frac (3412829722743724904574565807045527904489607693177040418317295548880316237532415721628560389680479304143958524413685286044) (3408918344103687798611599002336557571784921201661279416972929098584516256058376225227462350822671484916959854249209419469) := by simp only [q11EdgeS005G036082E0LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G036082E0LogH1 = N3.frac (1055513426221277757665287893791263186656398423638082616158587143417674973655920297352930810685423) (3160011301272717472494128287413163689941426879913336669169817510296544467588336783613308986104109) := by simp only [q11EdgeS005G036082E0LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1078767769827507012139041 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3160011301272717472494128287413163689941426879913336669169817510296544467588336783613308986104109 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3408918344103687798611599002336557571784921201661279416972929098584516256058376225227462350822671484916959854249209419469 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3705664506836054997025 : Int) * (1055513426221277757665287893791263186656398423638082616158587143417674973655920297352930810685423 : Int) * (3408918344103687798611599002336557571784921201661279416972929098584516256058376225227462350822671484916959854249209419469 : Int) = (3911378640037105962966804708970332704686491515761001344366450295799981474039496401098038857807819226998670164475866575 : Int) * 1078767769827507012139041 * 3160011301272717472494128287413163689941426879913336669169817510296544467588336783613308986104109 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G036082E0LogY ^ 2) * q11EdgeS005G036082E0LogH1) = N3.frac (3911378640037105962966804708970332704686491515761001344366450295799981474039496401098038857807819226998670164475866575) (3408918344103687798611599002336557571784921201661279416972929098584516256058376225227462350822671484916959854249209419469) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3408918344103687798611599002336557571784921201661279416972929098584516256058376225227462350822671484916959854249209419469 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3408918344103687798611599002336557571784921201661279416972929098584516256058376225227462350822671484916959854249209419469 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3408918344103687798611599002336557571784921201661279416972929098584516256058376225227462350822671484916959854249209419469 + (3911378640037105962966804708970332704686491515761001344366450295799981474039496401098038857807819226998670164475866575 : Int) * 1) * (3408918344103687798611599002336557571784921201661279416972929098584516256058376225227462350822671484916959854249209419469 : Int) = (3412829722743724904574565807045527904489607693177040418317295548880316237532415721628560389680479304143958524413685286044 : Int) * 1 * 3408918344103687798611599002336557571784921201661279416972929098584516256058376225227462350822671484916959854249209419469 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G036082E0LogY ^ 2) * q11EdgeS005G036082E0LogH1)) = N3.frac (3412829722743724904574565807045527904489607693177040418317295548880316237532415721628560389680479304143958524413685286044) (3408918344103687798611599002336557571784921201661279416972929098584516256058376225227462350822671484916959854249209419469) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3408918344103687798611599002336557571784921201661279416972929098584516256058376225227462350822671484916959854249209419469 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3408918344103687798611599002336557571784921201661279416972929098584516256058376225227462350822671484916959854249209419469 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3412829722743724904574565807045527904489607693177040418317295548880316237532415721628560389680479304143958524413685286044 : Int) * 3408918344103687798611599002336557571784921201661279416972929098584516256058376225227462350822671484916959854249209419469 = (3412829722743724904574565807045527904489607693177040418317295548880316237532415721628560389680479304143958524413685286044 : Int) * 3408918344103687798611599002336557571784921201661279416972929098584516256058376225227462350822671484916959854249209419469 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G036082E0LogY ^ 2) * q11EdgeS005G036082E0LogH1)) = q11EdgeS005G036082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G036082E0LogY ^ 2) 0 5 q11EdgeS005G036082E0LogH1 q11EdgeS005G036082E0LogH0 q11EdgeS005G036082E0LogH1_exact hBridge32
theorem q11EdgeS005G036082E0LogP0_exact : (q11EdgeS005G036082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G036082E0LogP0 := by
  have hBridge1 : q11EdgeS005G036082E0LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G036082E0LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G036082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G036082E0LogP1_exact : (q11EdgeS005G036082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G036082E0LogP1 := by
  have hBridge1 : q11EdgeS005G036082E0LogP1 = N3.frac (3705664506836054997025) (1078767769827507012139041) := by simp only [q11EdgeS005G036082E0LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082E0LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G036082E0LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082E0LogY = N3.frac (-60874169455) (1038637458321) := by simp only [q11EdgeS005G036082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1038637458321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1038637458321 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1078767769827507012139041 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-60874169455 : Int) * (-60874169455 : Int) * (1078767769827507012139041 : Int) = (3705664506836054997025 : Int) * 1038637458321 * 1038637458321 := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082E0LogY * q11EdgeS005G036082E0LogY) = N3.frac (3705664506836054997025) (1078767769827507012139041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082E0LogY ^ 2) = (q11EdgeS005G036082E0LogY * q11EdgeS005G036082E0LogY) := pow_two q11EdgeS005G036082E0LogY
  have hBridge10 : (q11EdgeS005G036082E0LogY ^ 2) = N3.frac (3705664506836054997025) (1078767769827507012139041) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1078767769827507012139041 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1078767769827507012139041 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (3705664506836054997025 : Int) * (1078767769827507012139041 : Int) = (3705664506836054997025 : Int) * 1 * 1078767769827507012139041 := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082E0LogP0 * (q11EdgeS005G036082E0LogY ^ 2)) = N3.frac (3705664506836054997025) (1078767769827507012139041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1078767769827507012139041 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1078767769827507012139041 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3705664506836054997025 : Int) * 1078767769827507012139041 = (3705664506836054997025 : Int) * 1078767769827507012139041 := by decide +kernel
  have hBridge19 : (q11EdgeS005G036082E0LogP0 * (q11EdgeS005G036082E0LogY ^ 2)) = q11EdgeS005G036082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082E0LogY ^ 2) 0 q11EdgeS005G036082E0LogP0 q11EdgeS005G036082E0LogP1 q11EdgeS005G036082E0LogP0_exact hBridge19
theorem q11EdgeS005G036082E0LogP2_exact : (q11EdgeS005G036082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G036082E0LogP2 := by
  have hBridge1 : q11EdgeS005G036082E0LogP2 = N3.frac (13731949437224502691777944147350472758850625) (1163739901218613148318946209878340948930316399681) := by simp only [q11EdgeS005G036082E0LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082E0LogP1 = N3.frac (3705664506836054997025) (1078767769827507012139041) := by simp only [q11EdgeS005G036082E0LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082E0LogY = N3.frac (-60874169455) (1038637458321) := by simp only [q11EdgeS005G036082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1038637458321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1038637458321 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1078767769827507012139041 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-60874169455 : Int) * (-60874169455 : Int) * (1078767769827507012139041 : Int) = (3705664506836054997025 : Int) * 1038637458321 * 1038637458321 := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082E0LogY * q11EdgeS005G036082E0LogY) = N3.frac (3705664506836054997025) (1078767769827507012139041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082E0LogY ^ 2) = (q11EdgeS005G036082E0LogY * q11EdgeS005G036082E0LogY) := pow_two q11EdgeS005G036082E0LogY
  have hBridge10 : (q11EdgeS005G036082E0LogY ^ 2) = N3.frac (3705664506836054997025) (1078767769827507012139041) := hBridge9.trans hBridge8
  have hInt11 : (1078767769827507012139041 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1078767769827507012139041 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1163739901218613148318946209878340948930316399681 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3705664506836054997025 : Int) * (3705664506836054997025 : Int) * (1163739901218613148318946209878340948930316399681 : Int) = (13731949437224502691777944147350472758850625 : Int) * 1078767769827507012139041 * 1078767769827507012139041 := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082E0LogP1 * (q11EdgeS005G036082E0LogY ^ 2)) = N3.frac (13731949437224502691777944147350472758850625) (1163739901218613148318946209878340948930316399681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1163739901218613148318946209878340948930316399681 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1163739901218613148318946209878340948930316399681 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (13731949437224502691777944147350472758850625 : Int) * 1163739901218613148318946209878340948930316399681 = (13731949437224502691777944147350472758850625 : Int) * 1163739901218613148318946209878340948930316399681 := by decide +kernel
  have hBridge19 : (q11EdgeS005G036082E0LogP1 * (q11EdgeS005G036082E0LogY ^ 2)) = q11EdgeS005G036082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082E0LogY ^ 2) 1 q11EdgeS005G036082E0LogP1 q11EdgeS005G036082E0LogP2 q11EdgeS005G036082E0LogP1_exact hBridge19
theorem q11EdgeS005G036082E0LogP3_exact : (q11EdgeS005G036082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G036082E0LogP3 := by
  have hBridge1 : q11EdgeS005G036082E0LogP3 = N3.frac (50885997639190179724309167682718594430866374082449452826794390625) (1255405097896886615850492988016124818779465761082249805683842185700045921) := by simp only [q11EdgeS005G036082E0LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082E0LogP2 = N3.frac (13731949437224502691777944147350472758850625) (1163739901218613148318946209878340948930316399681) := by simp only [q11EdgeS005G036082E0LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082E0LogY = N3.frac (-60874169455) (1038637458321) := by simp only [q11EdgeS005G036082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1038637458321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1038637458321 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1078767769827507012139041 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-60874169455 : Int) * (-60874169455 : Int) * (1078767769827507012139041 : Int) = (3705664506836054997025 : Int) * 1038637458321 * 1038637458321 := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082E0LogY * q11EdgeS005G036082E0LogY) = N3.frac (3705664506836054997025) (1078767769827507012139041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082E0LogY ^ 2) = (q11EdgeS005G036082E0LogY * q11EdgeS005G036082E0LogY) := pow_two q11EdgeS005G036082E0LogY
  have hBridge10 : (q11EdgeS005G036082E0LogY ^ 2) = N3.frac (3705664506836054997025) (1078767769827507012139041) := hBridge9.trans hBridge8
  have hInt11 : (1163739901218613148318946209878340948930316399681 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1078767769827507012139041 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1255405097896886615850492988016124818779465761082249805683842185700045921 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (13731949437224502691777944147350472758850625 : Int) * (3705664506836054997025 : Int) * (1255405097896886615850492988016124818779465761082249805683842185700045921 : Int) = (50885997639190179724309167682718594430866374082449452826794390625 : Int) * 1163739901218613148318946209878340948930316399681 * 1078767769827507012139041 := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082E0LogP2 * (q11EdgeS005G036082E0LogY ^ 2)) = N3.frac (50885997639190179724309167682718594430866374082449452826794390625) (1255405097896886615850492988016124818779465761082249805683842185700045921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1255405097896886615850492988016124818779465761082249805683842185700045921 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1255405097896886615850492988016124818779465761082249805683842185700045921 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (50885997639190179724309167682718594430866374082449452826794390625 : Int) * 1255405097896886615850492988016124818779465761082249805683842185700045921 = (50885997639190179724309167682718594430866374082449452826794390625 : Int) * 1255405097896886615850492988016124818779465761082249805683842185700045921 := by decide +kernel
  have hBridge19 : (q11EdgeS005G036082E0LogP2 * (q11EdgeS005G036082E0LogY ^ 2)) = q11EdgeS005G036082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082E0LogY ^ 2) 2 q11EdgeS005G036082E0LogP2 q11EdgeS005G036082E0LogP3 q11EdgeS005G036082E0LogP2_exact hBridge19
theorem q11EdgeS005G036082E0LogP4_exact : (q11EdgeS005G036082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G036082E0LogP4 := by
  have hBridge1 : q11EdgeS005G036082E0LogP4 = N3.frac (188566435346490336192980650785069081475826313877061422831048153486780118344271062890625) (1354290557688307488211769266034213009974897234248572858215636075841376200395001478691418136901761) := by simp only [q11EdgeS005G036082E0LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082E0LogP3 = N3.frac (50885997639190179724309167682718594430866374082449452826794390625) (1255405097896886615850492988016124818779465761082249805683842185700045921) := by simp only [q11EdgeS005G036082E0LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082E0LogY = N3.frac (-60874169455) (1038637458321) := by simp only [q11EdgeS005G036082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1038637458321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1038637458321 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1078767769827507012139041 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-60874169455 : Int) * (-60874169455 : Int) * (1078767769827507012139041 : Int) = (3705664506836054997025 : Int) * 1038637458321 * 1038637458321 := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082E0LogY * q11EdgeS005G036082E0LogY) = N3.frac (3705664506836054997025) (1078767769827507012139041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082E0LogY ^ 2) = (q11EdgeS005G036082E0LogY * q11EdgeS005G036082E0LogY) := pow_two q11EdgeS005G036082E0LogY
  have hBridge10 : (q11EdgeS005G036082E0LogY ^ 2) = N3.frac (3705664506836054997025) (1078767769827507012139041) := hBridge9.trans hBridge8
  have hInt11 : (1255405097896886615850492988016124818779465761082249805683842185700045921 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1078767769827507012139041 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1354290557688307488211769266034213009974897234248572858215636075841376200395001478691418136901761 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (50885997639190179724309167682718594430866374082449452826794390625 : Int) * (3705664506836054997025 : Int) * (1354290557688307488211769266034213009974897234248572858215636075841376200395001478691418136901761 : Int) = (188566435346490336192980650785069081475826313877061422831048153486780118344271062890625 : Int) * 1255405097896886615850492988016124818779465761082249805683842185700045921 * 1078767769827507012139041 := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082E0LogP3 * (q11EdgeS005G036082E0LogY ^ 2)) = N3.frac (188566435346490336192980650785069081475826313877061422831048153486780118344271062890625) (1354290557688307488211769266034213009974897234248572858215636075841376200395001478691418136901761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1354290557688307488211769266034213009974897234248572858215636075841376200395001478691418136901761 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1354290557688307488211769266034213009974897234248572858215636075841376200395001478691418136901761 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (188566435346490336192980650785069081475826313877061422831048153486780118344271062890625 : Int) * 1354290557688307488211769266034213009974897234248572858215636075841376200395001478691418136901761 = (188566435346490336192980650785069081475826313877061422831048153486780118344271062890625 : Int) * 1354290557688307488211769266034213009974897234248572858215636075841376200395001478691418136901761 := by decide +kernel
  have hBridge19 : (q11EdgeS005G036082E0LogP3 * (q11EdgeS005G036082E0LogY ^ 2)) = q11EdgeS005G036082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082E0LogY ^ 2) 3 q11EdgeS005G036082E0LogP3 q11EdgeS005G036082E0LogP4 q11EdgeS005G036082E0LogP3_exact hBridge19
theorem q11EdgeS005G036082E0LogP5_exact : (q11EdgeS005G036082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G036082E0LogP5 := by
  have hBridge1 : q11EdgeS005G036082E0LogP5 = N3.frac (698763946644084961044960396829025217800985163182733213624776481233555455815866461415831514067065072275390625) (1460965004615866199404971001001381816479251943569119750131255327964792681167875525097483864638287779250125651821089751201) := by simp only [q11EdgeS005G036082E0LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082E0LogP4 = N3.frac (188566435346490336192980650785069081475826313877061422831048153486780118344271062890625) (1354290557688307488211769266034213009974897234248572858215636075841376200395001478691418136901761) := by simp only [q11EdgeS005G036082E0LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082E0LogY = N3.frac (-60874169455) (1038637458321) := by simp only [q11EdgeS005G036082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1038637458321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1038637458321 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1078767769827507012139041 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-60874169455 : Int) * (-60874169455 : Int) * (1078767769827507012139041 : Int) = (3705664506836054997025 : Int) * 1038637458321 * 1038637458321 := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082E0LogY * q11EdgeS005G036082E0LogY) = N3.frac (3705664506836054997025) (1078767769827507012139041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082E0LogY ^ 2) = (q11EdgeS005G036082E0LogY * q11EdgeS005G036082E0LogY) := pow_two q11EdgeS005G036082E0LogY
  have hBridge10 : (q11EdgeS005G036082E0LogY ^ 2) = N3.frac (3705664506836054997025) (1078767769827507012139041) := hBridge9.trans hBridge8
  have hInt11 : (1354290557688307488211769266034213009974897234248572858215636075841376200395001478691418136901761 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1078767769827507012139041 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1460965004615866199404971001001381816479251943569119750131255327964792681167875525097483864638287779250125651821089751201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (188566435346490336192980650785069081475826313877061422831048153486780118344271062890625 : Int) * (3705664506836054997025 : Int) * (1460965004615866199404971001001381816479251943569119750131255327964792681167875525097483864638287779250125651821089751201 : Int) = (698763946644084961044960396829025217800985163182733213624776481233555455815866461415831514067065072275390625 : Int) * 1354290557688307488211769266034213009974897234248572858215636075841376200395001478691418136901761 * 1078767769827507012139041 := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082E0LogP4 * (q11EdgeS005G036082E0LogY ^ 2)) = N3.frac (698763946644084961044960396829025217800985163182733213624776481233555455815866461415831514067065072275390625) (1460965004615866199404971001001381816479251943569119750131255327964792681167875525097483864638287779250125651821089751201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1460965004615866199404971001001381816479251943569119750131255327964792681167875525097483864638287779250125651821089751201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1460965004615866199404971001001381816479251943569119750131255327964792681167875525097483864638287779250125651821089751201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (698763946644084961044960396829025217800985163182733213624776481233555455815866461415831514067065072275390625 : Int) * 1460965004615866199404971001001381816479251943569119750131255327964792681167875525097483864638287779250125651821089751201 = (698763946644084961044960396829025217800985163182733213624776481233555455815866461415831514067065072275390625 : Int) * 1460965004615866199404971001001381816479251943569119750131255327964792681167875525097483864638287779250125651821089751201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G036082E0LogP4 * (q11EdgeS005G036082E0LogY ^ 2)) = q11EdgeS005G036082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082E0LogY ^ 2) 4 q11EdgeS005G036082E0LogP4 q11EdgeS005G036082E0LogP5 q11EdgeS005G036082E0LogP4_exact hBridge19
theorem q11EdgeS005G036082E0LogP6_exact : (q11EdgeS005G036082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G036082E0LogP6 := by
  have hBridge1 : q11EdgeS005G036082E0LogP6 = N3.frac (2589384755735668544325400123545285305646163588941125089443458965139192739283517792646772101501373035704481030999339368965087890625) (1576041959825491467743985375928155811297259101729084475106098336705038394642222899527366261512956162031743777411267027929606899924019061508738241) := by simp only [q11EdgeS005G036082E0LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082E0LogP5 = N3.frac (698763946644084961044960396829025217800985163182733213624776481233555455815866461415831514067065072275390625) (1460965004615866199404971001001381816479251943569119750131255327964792681167875525097483864638287779250125651821089751201) := by simp only [q11EdgeS005G036082E0LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082E0LogY = N3.frac (-60874169455) (1038637458321) := by simp only [q11EdgeS005G036082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1038637458321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1038637458321 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1078767769827507012139041 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-60874169455 : Int) * (-60874169455 : Int) * (1078767769827507012139041 : Int) = (3705664506836054997025 : Int) * 1038637458321 * 1038637458321 := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082E0LogY * q11EdgeS005G036082E0LogY) = N3.frac (3705664506836054997025) (1078767769827507012139041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082E0LogY ^ 2) = (q11EdgeS005G036082E0LogY * q11EdgeS005G036082E0LogY) := pow_two q11EdgeS005G036082E0LogY
  have hBridge10 : (q11EdgeS005G036082E0LogY ^ 2) = N3.frac (3705664506836054997025) (1078767769827507012139041) := hBridge9.trans hBridge8
  have hInt11 : (1460965004615866199404971001001381816479251943569119750131255327964792681167875525097483864638287779250125651821089751201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1078767769827507012139041 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1576041959825491467743985375928155811297259101729084475106098336705038394642222899527366261512956162031743777411267027929606899924019061508738241 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (698763946644084961044960396829025217800985163182733213624776481233555455815866461415831514067065072275390625 : Int) * (3705664506836054997025 : Int) * (1576041959825491467743985375928155811297259101729084475106098336705038394642222899527366261512956162031743777411267027929606899924019061508738241 : Int) = (2589384755735668544325400123545285305646163588941125089443458965139192739283517792646772101501373035704481030999339368965087890625 : Int) * 1460965004615866199404971001001381816479251943569119750131255327964792681167875525097483864638287779250125651821089751201 * 1078767769827507012139041 := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082E0LogP5 * (q11EdgeS005G036082E0LogY ^ 2)) = N3.frac (2589384755735668544325400123545285305646163588941125089443458965139192739283517792646772101501373035704481030999339368965087890625) (1576041959825491467743985375928155811297259101729084475106098336705038394642222899527366261512956162031743777411267027929606899924019061508738241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1576041959825491467743985375928155811297259101729084475106098336705038394642222899527366261512956162031743777411267027929606899924019061508738241 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1576041959825491467743985375928155811297259101729084475106098336705038394642222899527366261512956162031743777411267027929606899924019061508738241 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2589384755735668544325400123545285305646163588941125089443458965139192739283517792646772101501373035704481030999339368965087890625 : Int) * 1576041959825491467743985375928155811297259101729084475106098336705038394642222899527366261512956162031743777411267027929606899924019061508738241 = (2589384755735668544325400123545285305646163588941125089443458965139192739283517792646772101501373035704481030999339368965087890625 : Int) * 1576041959825491467743985375928155811297259101729084475106098336705038394642222899527366261512956162031743777411267027929606899924019061508738241 := by decide +kernel
  have hBridge19 : (q11EdgeS005G036082E0LogP5 * (q11EdgeS005G036082E0LogY ^ 2)) = q11EdgeS005G036082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082E0LogY ^ 2) 5 q11EdgeS005G036082E0LogP5 q11EdgeS005G036082E0LogP6 q11EdgeS005G036082E0LogP5_exact hBridge19
def q11EdgeS005G036082E0LogPositive : QI := ⟨((-3177525385517 : Rat) / 1099511627776), ((-3177525385515 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G036082E0LogPositive_exact : logPos q11EdgeS005G036082E0LogArgument q11EdgeS005G036082E0LogK = q11EdgeS005G036082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G036082E0LogArgument q11EdgeS005G036082E0LogK q11EdgeS005G036082E0LogDown q11EdgeS005G036082E0LogUp q11EdgeS005G036082E0LogY q11EdgeS005G036082E0LogH0 q11EdgeS005G036082E0LogP6 q11EdgeS005G036082E0LogPositive
    q11EdgeS005G036082E0LogDown_exact q11EdgeS005G036082E0LogUp_exact q11EdgeS005G036082E0LogY_exact q11EdgeS005G036082E0LogH0_exact q11EdgeS005G036082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082E0LogDown = N3.frac (488881644433) (549755813888) := by simp only [q11EdgeS005G036082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G036082E0LogUp = N3.frac (977763288867) (1099511627776) := by simp only [q11EdgeS005G036082E0LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G036082E0LogY = N3.frac (-60874169455) (1038637458321) := by simp only [q11EdgeS005G036082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G036082E0LogH0 = N3.frac (3412829722743724904574565807045527904489607693177040418317295548880316237532415721628560389680479304143958524413685286044) (3408918344103687798611599002336557571784921201661279416972929098584516256058376225227462350822671484916959854249209419469) := by simp only [q11EdgeS005G036082E0LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G036082E0LogP6 = N3.frac (2589384755735668544325400123545285305646163588941125089443458965139192739283517792646772101501373035704481030999339368965087890625) (1576041959825491467743985375928155811297259101729084475106098336705038394642222899527366261512956162031743777411267027929606899924019061508738241) := by simp only [q11EdgeS005G036082E0LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (488881644433 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G036082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1038637458321 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-60874169455 : Int) * 1 < (0 : Int) * 1038637458321 := by decide +kernel
  have hBridge16 : q11EdgeS005G036082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G036082E0LogY) = N3.frac (60874169455) (1038637458321) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-60874169455) (1038637458321))
  have hInt18 : (1038637458321 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3408918344103687798611599002336557571784921201661279416972929098584516256058376225227462350822671484916959854249209419469 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3540630284543686372032850900456501496579378060166736336405755826616363602997778700372625736147179134477314070763793483160934093451549 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-60874169455 : Int) * (3412829722743724904574565807045527904489607693177040418317295548880316237532415721628560389680479304143958524413685286044 : Int) * (3540630284543686372032850900456501496579378060166736336405755826616363602997778700372625736147179134477314070763793483160934093451549 : Int) = (-207753174863362177378975823621138298557831434000930805740031135199857606157536305693923093729110330466079814929650432623682602586020 : Int) * 1038637458321 * 3408918344103687798611599002336557571784921201661279416972929098584516256058376225227462350822671484916959854249209419469 := by decide +kernel
  have hBridge22 : (q11EdgeS005G036082E0LogY * q11EdgeS005G036082E0LogH0) = N3.frac (-207753174863362177378975823621138298557831434000930805740031135199857606157536305693923093729110330466079814929650432623682602586020) (3540630284543686372032850900456501496579378060166736336405755826616363602997778700372625736147179134477314070763793483160934093451549) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (3540630284543686372032850900456501496579378060166736336405755826616363602997778700372625736147179134477314070763793483160934093451549 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3540630284543686372032850900456501496579378060166736336405755826616363602997778700372625736147179134477314070763793483160934093451549 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-207753174863362177378975823621138298557831434000930805740031135199857606157536305693923093729110330466079814929650432623682602586020 : Int) * (3540630284543686372032850900456501496579378060166736336405755826616363602997778700372625736147179134477314070763793483160934093451549 : Int) = (-415506349726724354757951647242276597115662868001861611480062270399715212315072611387846187458220660932159629859300865247365205172040 : Int) * 1 * 3540630284543686372032850900456501496579378060166736336405755826616363602997778700372625736147179134477314070763793483160934093451549 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G036082E0LogY * q11EdgeS005G036082E0LogH0)) = N3.frac (-415506349726724354757951647242276597115662868001861611480062270399715212315072611387846187458220660932159629859300865247365205172040) (3540630284543686372032850900456501496579378060166736336405755826616363602997778700372625736147179134477314070763793483160934093451549) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1038637458321 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1576041959825491467743985375928155811297259101729084475106098336705038394642222899527366261512956162031743777411267027929606899924019061508738241 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1636936215360396050762284726789013448146650891213679875546498373242406740085916536514646646041064592143745400289945958997038629441747366064591650163936353361 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (60874169455 : Int) * (2589384755735668544325400123545285305646163588941125089443458965139192739283517792646772101501373035704481030999339368965087890625 : Int) * (1636936215360396050762284726789013448146650891213679875546498373242406740085916536514646646041064592143745400289945958997038629441747366064591650163936353361 : Int) = (157626646404846870154977585781373633062226030583853012713133152685222156473050497398087157865561042090642343583886892739433528232874755859375 : Int) * 1038637458321 * 1576041959825491467743985375928155811297259101729084475106098336705038394642222899527366261512956162031743777411267027929606899924019061508738241 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G036082E0LogY) * q11EdgeS005G036082E0LogP6) = N3.frac (157626646404846870154977585781373633062226030583853012713133152685222156473050497398087157865561042090642343583886892739433528232874755859375) (1636936215360396050762284726789013448146650891213679875546498373242406740085916536514646646041064592143745400289945958997038629441747366064591650163936353361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1038637458321 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1038637458321 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1078767769827507012139041 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-60874169455 : Int) * (-60874169455 : Int) * (1078767769827507012139041 : Int) = (3705664506836054997025 : Int) * 1038637458321 * 1038637458321 := by decide +kernel
  have hBridge37 : (q11EdgeS005G036082E0LogY * q11EdgeS005G036082E0LogY) = N3.frac (3705664506836054997025) (1078767769827507012139041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G036082E0LogY ^ 2) = (q11EdgeS005G036082E0LogY * q11EdgeS005G036082E0LogY) := pow_two q11EdgeS005G036082E0LogY
  have hBridge39 : (q11EdgeS005G036082E0LogY ^ 2) = N3.frac (3705664506836054997025) (1078767769827507012139041) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1078767769827507012139041 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1078767769827507012139041 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 1078767769827507012139041 - (3705664506836054997025 : Int) * 1) * (1078767769827507012139041 : Int) = (1075062105320670957142016 : Int) * 1 * 1078767769827507012139041 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G036082E0LogY ^ 2)) = N3.frac (1075062105320670957142016) (1078767769827507012139041) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1636936215360396050762284726789013448146650891213679875546498373242406740085916536514646646041064592143745400289945958997038629441747366064591650163936353361 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1078767769827507012139041 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1631313191941569316203463793962843053148539386662688623865591943528321330541959209079760528476685577763652963761168244120970345374911428364113085933432078336 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (1075062105320670957142016 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (157626646404846870154977585781373633062226030583853012713133152685222156473050497398087157865561042090642343583886892739433528232874755859375 : Int) * 1078767769827507012139041 * (1631313191941569316203463793962843053148539386662688623865591943528321330541959209079760528476685577763652963761168244120970345374911428364113085933432078336 : Int) = (157626646404846870154977585781373633062226030583853012713133152685222156473050497398087157865561042090642343583886892739433528232874755859375 : Int) * 1636936215360396050762284726789013448146650891213679875546498373242406740085916536514646646041064592143745400289945958997038629441747366064591650163936353361 * (1075062105320670957142016 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G036082E0LogY) * q11EdgeS005G036082E0LogP6) / ((1 : Rat) - (q11EdgeS005G036082E0LogY ^ 2))) = N3.frac (157626646404846870154977585781373633062226030583853012713133152685222156473050497398087157865561042090642343583886892739433528232874755859375) (1631313191941569316203463793962843053148539386662688623865591943528321330541959209079760528476685577763652963761168244120970345374911428364113085933432078336) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (1631313191941569316203463793962843053148539386662688623865591943528321330541959209079760528476685577763652963761168244120970345374911428364113085933432078336 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (815656595970784658101731896981421526574269693331344311932795971764160665270979604539880264238342788881826481880584122060485172687455714182056542966716039168 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (157626646404846870154977585781373633062226030583853012713133152685222156473050497398087157865561042090642343583886892739433528232874755859375 : Int) * (815656595970784658101731896981421526574269693331344311932795971764160665270979604539880264238342788881826481880584122060485172687455714182056542966716039168 : Int) = (157626646404846870154977585781373633062226030583853012713133152685222156473050497398087157865561042090642343583886892739433528232874755859375 : Int) * 1 * 1631313191941569316203463793962843053148539386662688623865591943528321330541959209079760528476685577763652963761168244120970345374911428364113085933432078336 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G036082E0LogY) * q11EdgeS005G036082E0LogP6) / ((1 : Rat) - (q11EdgeS005G036082E0LogY ^ 2)))) = N3.frac (157626646404846870154977585781373633062226030583853012713133152685222156473050497398087157865561042090642343583886892739433528232874755859375) (815656595970784658101731896981421526574269693331344311932795971764160665270979604539880264238342788881826481880584122060485172687455714182056542966716039168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-4 : Rat) = N3.frac (-4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-4 : Int)
  have hBridge61 : (q11EdgeS005G036082E0LogK : Rat) = (-4 : Rat) := by simp only [q11EdgeS005G036082E0LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS005G036082E0LogK : Rat) = N3.frac (-4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (-4 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (q11EdgeS005G036082E0LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((977763288867 : Int) * 549755813888 - (488881644433 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeS005G036082E0LogUp - q11EdgeS005G036082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (977763288866 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (488881644433 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (977763288866 : Int) = (1 : Int) * 1099511627776 * (488881644433 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G036082E0LogUp - q11EdgeS005G036082E0LogDown) / q11EdgeS005G036082E0LogDown) = N3.frac (1) (977763288866) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (3540630284543686372032850900456501496579378060166736336405755826616363602997778700372625736147179134477314070763793483160934093451549 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (815656595970784658101731896981421526574269693331344311932795971764160665270979604539880264238342788881826481880584122060485172687455714182056542966716039168 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (815656595970784658101731896981421526574269693331344311932795971764160665270979604539880264238342788881826481880584122060485172687455714182056542966716039168 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-415506349726724354757951647242276597115662868001861611480062270399715212315072611387846187458220660932159629859300865247365205172040 : Int) * 815656595970784658101731896981421526574269693331344311932795971764160665270979604539880264238342788881826481880584122060485172687455714182056542966716039168 - (157626646404846870154977585781373633062226030583853012713133152685222156473050497398087157865561042090642343583886892739433528232874755859375 : Int) * 3540630284543686372032850900456501496579378060166736336405755826616363602997778700372625736147179134477314070763793483160934093451549) * (815656595970784658101731896981421526574269693331344311932795971764160665270979604539880264238342788881826481880584122060485172687455714182056542966716039168 : Int) = (-95720385238140003007997304943455083734788772745410353528305054255303390455278226196460052146660196024894474465809729496881401525444737282283068607611380655 : Int) * 3540630284543686372032850900456501496579378060166736336405755826616363602997778700372625736147179134477314070763793483160934093451549 * 815656595970784658101731896981421526574269693331344311932795971764160665270979604539880264238342788881826481880584122060485172687455714182056542966716039168 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G036082E0LogY * q11EdgeS005G036082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS005G036082E0LogY) * q11EdgeS005G036082E0LogP6) / ((1 : Rat) - (q11EdgeS005G036082E0LogY ^ 2))))) = N3.frac (-95720385238140003007997304943455083734788772745410353528305054255303390455278226196460052146660196024894474465809729496881401525444737282283068607611380655) (815656595970784658101731896981421526574269693331344311932795971764160665270979604539880264238342788881826481880584122060485172687455714182056542966716039168) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (-4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G036082E0LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (815656595970784658101731896981421526574269693331344311932795971764160665270979604539880264238342788881826481880584122060485172687455714182056542966716039168 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (388935373292343453455797146311484111106047484079048305479429231531219799647798349637928135031863588753617516460697232275240503638961655703571578486784000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-95720385238140003007997304943455083734788772745410353528305054255303390455278226196460052146660196024894474465809729496881401525444737282283068607611380655 : Int) * 125000000000000000000 + (-346573590279972654709 : Int) * 815656595970784658101731896981421526574269693331344311932795971764160665270979604539880264238342788881826481880584122060485172687455714182056542966716039168) * (388935373292343453455797146311484111106047484079048305479429231531219799647798349637928135031863588753617516460697232275240503638961655703571578486784000000000000000000000 : Int) = (-1124000866149533908676476614405838436216143548152073014826075940800890327157344704268782839224200693268980886080329500135100334196511046814780843724584051721359196600473723 : Int) * 815656595970784658101731896981421526574269693331344311932795971764160665270979604539880264238342788881826481880584122060485172687455714182056542966716039168 * 125000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G036082E0LogY * q11EdgeS005G036082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS005G036082E0LogY) * q11EdgeS005G036082E0LogP6) / ((1 : Rat) - (q11EdgeS005G036082E0LogY ^ 2))))) + ((q11EdgeS005G036082E0LogK : Rat) * L2.hi)) = N3.frac (-1124000866149533908676476614405838436216143548152073014826075940800890327157344704268782839224200693268980886080329500135100334196511046814780843724584051721359196600473723) (388935373292343453455797146311484111106047484079048305479429231531219799647798349637928135031863588753617516460697232275240503638961655703571578486784000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (3540630284543686372032850900456501496579378060166736336405755826616363602997778700372625736147179134477314070763793483160934093451549 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (815656595970784658101731896981421526574269693331344311932795971764160665270979604539880264238342788881826481880584122060485172687455714182056542966716039168 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (815656595970784658101731896981421526574269693331344311932795971764160665270979604539880264238342788881826481880584122060485172687455714182056542966716039168 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-415506349726724354757951647242276597115662868001861611480062270399715212315072611387846187458220660932159629859300865247365205172040 : Int) * 815656595970784658101731896981421526574269693331344311932795971764160665270979604539880264238342788881826481880584122060485172687455714182056542966716039168 + (157626646404846870154977585781373633062226030583853012713133152685222156473050497398087157865561042090642343583886892739433528232874755859375 : Int) * 3540630284543686372032850900456501496579378060166736336405755826616363602997778700372625736147179134477314070763793483160934093451549) * (815656595970784658101731896981421526574269693331344311932795971764160665270979604539880264238342788881826481880584122060485172687455714182056542966716039168 : Int) = (-95720385238139687754704495249714773779617209998144229076243886549277964188972855752147106045665399850578743343725548212194233751659258415226602858099661905 : Int) * 3540630284543686372032850900456501496579378060166736336405755826616363602997778700372625736147179134477314070763793483160934093451549 * 815656595970784658101731896981421526574269693331344311932795971764160665270979604539880264238342788881826481880584122060485172687455714182056542966716039168 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G036082E0LogY * q11EdgeS005G036082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G036082E0LogY) * q11EdgeS005G036082E0LogP6) / ((1 : Rat) - (q11EdgeS005G036082E0LogY ^ 2))))) = N3.frac (-95720385238139687754704495249714773779617209998144229076243886549277964188972855752147106045665399850578743343725548212194233751659258415226602858099661905) (815656595970784658101731896981421526574269693331344311932795971764160665270979604539880264238342788881826481880584122060485172687455714182056542966716039168) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (815656595970784658101731896981421526574269693331344311932795971764160665270979604539880264238342788881826481880584122060485172687455714182056542966716039168 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (977763288866 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (815656595970784658101731896981421526574269693331344311932795971764160665270979604539880264238342788881826481880584122060485172687455714182056542966716039168 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-95720385238139687754704495249714773779617209998144229076243886549277964188972855752147106045665399850578743343725548212194233751659258415226602858099661905 : Int) * 977763288866 + (1 : Int) * 815656595970784658101731896981421526574269693331344311932795971764160665270979604539880264238342788881826481880584122060485172687455714182056542966716039168) * (815656595970784658101731896981421526574269693331344311932795971764160665270979604539880264238342788881826481880584122060485172687455714182056542966716039168 : Int) = (-95720385237305481147380574394793887819108602433432906490473680220304200049371736958273541497345629671813940083827016555717829303600334238612981241704242257 : Int) * 815656595970784658101731896981421526574269693331344311932795971764160665270979604539880264238342788881826481880584122060485172687455714182056542966716039168 * 977763288866 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G036082E0LogY * q11EdgeS005G036082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G036082E0LogY) * q11EdgeS005G036082E0LogP6) / ((1 : Rat) - (q11EdgeS005G036082E0LogY ^ 2))))) + ((q11EdgeS005G036082E0LogUp - q11EdgeS005G036082E0LogDown) / q11EdgeS005G036082E0LogDown)) = N3.frac (-95720385237305481147380574394793887819108602433432906490473680220304200049371736958273541497345629671813940083827016555717829303600334238612981241704242257) (815656595970784658101731896981421526574269693331344311932795971764160665270979604539880264238342788881826481880584122060485172687455714182056542966716039168) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (-4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G036082E0LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (815656595970784658101731896981421526574269693331344311932795971764160665270979604539880264238342788881826481880584122060485172687455714182056542966716039168 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (388935373292343453455797146311484111106047484079048305479429231531219799647798349637928135031863588753617516460697232275240503638961655703571578486784000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-95720385237305481147380574394793887819108602433432906490473680220304200049371736958273541497345629671813940083827016555717829303600334238612981241704242257 : Int) * 250000000000000000000 + (-693147180559945309417 : Int) * 815656595970784658101731896981421526574269693331344311932795971764160665270979604539880264238342788881826481880584122060485172687455714182056542966716039168) * (388935373292343453455797146311484111106047484079048305479429231531219799647798349637928135031863588753617516460697232275240503638961655703571578486784000000000000000000000 : Int) = (-1124000866149135977642446006737655903644309414097935244581416301056930629599114460049363763587146972426981805689906638989751366573102376612567542992611852636730029915432837 : Int) * 815656595970784658101731896981421526574269693331344311932795971764160665270979604539880264238342788881826481880584122060485172687455714182056542966716039168 * 250000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G036082E0LogY * q11EdgeS005G036082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G036082E0LogY) * q11EdgeS005G036082E0LogP6) / ((1 : Rat) - (q11EdgeS005G036082E0LogY ^ 2))))) + ((q11EdgeS005G036082E0LogUp - q11EdgeS005G036082E0LogDown) / q11EdgeS005G036082E0LogDown)) + ((q11EdgeS005G036082E0LogK : Rat) * L2.lo)) = N3.frac (-1124000866149135977642446006737655903644309414097935244581416301056930629599114460049363763587146972426981805689906638989751366573102376612567542992611852636730029915432837) (388935373292343453455797146311484111106047484079048305479429231531219799647798349637928135031863588753617516460697232275240503638961655703571578486784000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (388935373292343453455797146311484111106047484079048305479429231531219799647798349637928135031863588753617516460697232275240503638961655703571578486784000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (-3177525385517 : Int) * 388935373292343453455797146311484111106047484079048305479429231531219799647798349637928135031863588753617516460697232275240503638961655703571578486784000000000000000000000 ≤ (-1124000866149533908676476614405838436216143548152073014826075940800890327157344704268782839224200693268980886080329500135100334196511046814780843724584051721359196600473723 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (-1124000866149533908676476614405838436216143548152073014826075940800890327157344704268782839224200693268980886080329500135100334196511046814780843724584051721359196600473723 : Int) * 1099511627776 < ((-3177525385517 : Int)+1) * 388935373292343453455797146311484111106047484079048305479429231531219799647798349637928135031863588753617516460697232275240503638961655703571578486784000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G036082E0LogY * q11EdgeS005G036082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS005G036082E0LogY) * q11EdgeS005G036082E0LogP6) / ((1 : Rat) - (q11EdgeS005G036082E0LogY ^ 2))))) + ((q11EdgeS005G036082E0LogK : Rat) * L2.hi))) = N3.frac (-3177525385517) 1099511627776 := root129_rdn_cert (-3177525385517 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (388935373292343453455797146311484111106047484079048305479429231531219799647798349637928135031863588753617516460697232275240503638961655703571578486784000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((-3177525385515 : Int)-1) * 388935373292343453455797146311484111106047484079048305479429231531219799647798349637928135031863588753617516460697232275240503638961655703571578486784000000000000000000000 < (-1124000866149135977642446006737655903644309414097935244581416301056930629599114460049363763587146972426981805689906638989751366573102376612567542992611852636730029915432837 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (-1124000866149135977642446006737655903644309414097935244581416301056930629599114460049363763587146972426981805689906638989751366573102376612567542992611852636730029915432837 : Int) * 1099511627776 ≤ (-3177525385515 : Int) * 388935373292343453455797146311484111106047484079048305479429231531219799647798349637928135031863588753617516460697232275240503638961655703571578486784000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G036082E0LogY * q11EdgeS005G036082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G036082E0LogY) * q11EdgeS005G036082E0LogP6) / ((1 : Rat) - (q11EdgeS005G036082E0LogY ^ 2))))) + ((q11EdgeS005G036082E0LogUp - q11EdgeS005G036082E0LogDown) / q11EdgeS005G036082E0LogDown)) + ((q11EdgeS005G036082E0LogK : Rat) * L2.lo))) = N3.frac (-3177525385515) 1099511627776 := root129_rup_cert (-3177525385515 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G036082E0LogPositive.lo = N3.frac (-3177525385517) (1099511627776) := by simp only [q11EdgeS005G036082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G036082E0LogPositive.hi = N3.frac (-3177525385515) (1099511627776) := by simp only [q11EdgeS005G036082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (-3177525385517 : Int) * 1099511627776 = (-3177525385517 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G036082E0LogY * q11EdgeS005G036082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS005G036082E0LogY) * q11EdgeS005G036082E0LogP6) / ((1 : Rat) - (q11EdgeS005G036082E0LogY ^ 2))))) + ((q11EdgeS005G036082E0LogK : Rat) * L2.hi))) = q11EdgeS005G036082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (-3177525385515 : Int) * 1099511627776 = (-3177525385515 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G036082E0LogY * q11EdgeS005G036082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G036082E0LogY) * q11EdgeS005G036082E0LogP6) / ((1 : Rat) - (q11EdgeS005G036082E0LogY ^ 2))))) + ((q11EdgeS005G036082E0LogUp - q11EdgeS005G036082E0LogDown) / q11EdgeS005G036082E0LogDown)) + ((q11EdgeS005G036082E0LogK : Rat) * L2.lo))) = q11EdgeS005G036082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G036082E0LogValue : QI := ⟨((-3177525385517 : Rat) / 1099511627776), ((-3177525385515 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G036082E0LogValue_exact : logI q11EdgeS005G036082E0LogArgument = q11EdgeS005G036082E0LogValue := by
  refine q11LogI082_exact q11EdgeS005G036082E0LogArgument q11EdgeS005G036082E0LogK q11EdgeS005G036082E0LogPositive q11EdgeS005G036082E0LogValue q11EdgeS005G036082E0LogK_exact q11EdgeS005G036082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082E0LogArgument = N3.frac (25642430821898433427939251706936521958590501041) (461365668752683275891641698903748484426025000000) := by simp only [q11EdgeS005G036082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (461365668752683275891641698903748484426025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 461365668752683275891641698903748484426025000000 < (25642430821898433427939251706936521958590501041 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G036082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G036082E0LogPositive.lo = N3.frac (-3177525385517) (1099511627776) := by simp only [q11EdgeS005G036082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G036082E0LogPositive.hi = N3.frac (-3177525385515) (1099511627776) := by simp only [q11EdgeS005G036082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G036082E0LogValue.lo = N3.frac (-3177525385517) (1099511627776) := by simp only [q11EdgeS005G036082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G036082E0LogValue.hi = N3.frac (-3177525385515) (1099511627776) := by simp only [q11EdgeS005G036082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-3177525385517 : Int) * 1099511627776 = (-3177525385517 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G036082E0LogPositive.lo = q11EdgeS005G036082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-3177525385515 : Int) * 1099511627776 = (-3177525385515 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G036082E0LogPositive.hi = q11EdgeS005G036082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G036082E0AtanMagnitude : Rat := ((89238703287522527088071 : Rat) / 132961966958450000000000)
def q11EdgeS005G036082E0AtanReduced : Rat := ((89238703287522527088071 : Rat) / 132961966958450000000000)
def q11EdgeS005G036082E0AtanRatio : Rat := ((-41931087725259891647716 : Rat) / 799563977696367581264213)
def q11EdgeS005G036082E0AtanDown : Rat := ((-57661075043 : Rat) / 1099511627776)
def q11EdgeS005G036082E0AtanUp : Rat := ((-28830537521 : Rat) / 549755813888)
def q11EdgeS005G036082E0AtanIndex : Nat := 3
theorem q11EdgeS005G036082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G036082E0AtanArgument = q11EdgeS005G036082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS005G036082E0AtanArgument = N3.frac (-89238703287522527088071) (132961966958450000000000) := by simp only [q11EdgeS005G036082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (132961966958450000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-89238703287522527088071 : Int) * 1 < (0 : Int) * 132961966958450000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G036082E0AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G036082E0AtanArgument) = N3.frac (89238703287522527088071) (132961966958450000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-89238703287522527088071) (132961966958450000000000))
  have hBridge8 : q11EdgeS005G036082E0AtanMagnitude = N3.frac (89238703287522527088071) (132961966958450000000000) := by simp only [q11EdgeS005G036082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (132961966958450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (132961966958450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (89238703287522527088071 : Int) * 132961966958450000000000 = (89238703287522527088071 : Int) * 132961966958450000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G036082E0AtanArgument) = q11EdgeS005G036082E0AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G036082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS005G036082E0AtanMagnitude = q11EdgeS005G036082E0AtanReduced := by
  have hBridge1 : q11EdgeS005G036082E0AtanMagnitude = N3.frac (89238703287522527088071) (132961966958450000000000) := by simp only [q11EdgeS005G036082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (132961966958450000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (89238703287522527088071 : Int) * 1 ≤ (1 : Int) * 132961966958450000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G036082E0AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G036082E0AtanReduced = N3.frac (89238703287522527088071) (132961966958450000000000) := by simp only [q11EdgeS005G036082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (132961966958450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (132961966958450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (89238703287522527088071 : Int) * 132961966958450000000000 = (89238703287522527088071 : Int) * 132961966958450000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G036082E0AtanMagnitude = q11EdgeS005G036082E0AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G036082E0AtanIndex_exact : atIdx q11EdgeS005G036082E0AtanReduced = q11EdgeS005G036082E0AtanIndex := by
  have hBridge1 : q11EdgeS005G036082E0AtanReduced = N3.frac (89238703287522527088071) (132961966958450000000000) := by simp only [q11EdgeS005G036082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (132961966958450000000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 132961966958450000000000 ≤ (89238703287522527088071 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G036082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (132961966958450000000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 132961966958450000000000 ≤ (89238703287522527088071 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G036082E0AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (132961966958450000000000 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 132961966958450000000000 ≤ (89238703287522527088071 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G036082E0AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G036082E0AtanIndex]
theorem q11EdgeS005G036082E0AtanRatio_exact : (q11EdgeS005G036082E0AtanReduced - (q11EdgeS005G036082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS005G036082E0AtanReduced * ((q11EdgeS005G036082E0AtanIndex : Rat) / 4)) = q11EdgeS005G036082E0AtanRatio := by
  have hBridge1 : q11EdgeS005G036082E0AtanReduced = N3.frac (89238703287522527088071) (132961966958450000000000) := by simp only [q11EdgeS005G036082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G036082E0AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G036082E0AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G036082E0AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G036082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (132961966958450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (132961966958450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((89238703287522527088071 : Int) * 4 - (3 : Int) * 132961966958450000000000) * (132961966958450000000000 : Int) = (-10482771931314972911929 : Int) * 132961966958450000000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G036082E0AtanReduced - ((q11EdgeS005G036082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (-10482771931314972911929) (132961966958450000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (132961966958450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (531847867833800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (89238703287522527088071 : Int) * (3 : Int) * (531847867833800000000000 : Int) = (267716109862567581264213 : Int) * 132961966958450000000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G036082E0AtanReduced * ((q11EdgeS005G036082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (267716109862567581264213) (531847867833800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (531847867833800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (531847867833800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 531847867833800000000000 + (267716109862567581264213 : Int) * 1) * (531847867833800000000000 : Int) = (799563977696367581264213 : Int) * 1 * 531847867833800000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G036082E0AtanReduced * ((q11EdgeS005G036082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (799563977696367581264213) (531847867833800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (132961966958450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (531847867833800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (799563977696367581264213 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (799563977696367581264213 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-10482771931314972911929 : Int) * 531847867833800000000000 * (799563977696367581264213 : Int) = (-41931087725259891647716 : Int) * 132961966958450000000000 * (799563977696367581264213 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G036082E0AtanReduced - ((q11EdgeS005G036082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G036082E0AtanReduced * ((q11EdgeS005G036082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-41931087725259891647716) (799563977696367581264213) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G036082E0AtanRatio = N3.frac (-41931087725259891647716) (799563977696367581264213) := by simp only [q11EdgeS005G036082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (799563977696367581264213 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (799563977696367581264213 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-41931087725259891647716 : Int) * 799563977696367581264213 = (-41931087725259891647716 : Int) * 799563977696367581264213 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G036082E0AtanReduced - ((q11EdgeS005G036082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G036082E0AtanReduced * ((q11EdgeS005G036082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G036082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G036082E0AtanDown_exact : rdn q11EdgeS005G036082E0AtanRatio = q11EdgeS005G036082E0AtanDown := by
  have hBridge1 : q11EdgeS005G036082E0AtanRatio = N3.frac (-41931087725259891647716) (799563977696367581264213) := by simp only [q11EdgeS005G036082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (799563977696367581264213 : Nat) := by decide +kernel
  have hInt3 : (-57661075043 : Int) * 799563977696367581264213 ≤ (-41931087725259891647716 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-41931087725259891647716 : Int) * 1099511627776 < ((-57661075043 : Int)+1) * 799563977696367581264213 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G036082E0AtanRatio) = N3.frac (-57661075043) 1099511627776 := root129_rdn_cert (-57661075043 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G036082E0AtanDown = N3.frac (-57661075043) (1099511627776) := by simp only [q11EdgeS005G036082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-57661075043 : Int) * 1099511627776 = (-57661075043 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G036082E0AtanRatio) = q11EdgeS005G036082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G036082E0AtanUp_exact : rup q11EdgeS005G036082E0AtanRatio = q11EdgeS005G036082E0AtanUp := by
  have hBridge1 : q11EdgeS005G036082E0AtanRatio = N3.frac (-41931087725259891647716) (799563977696367581264213) := by simp only [q11EdgeS005G036082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (799563977696367581264213 : Nat) := by decide +kernel
  have hInt3 : ((-57661075042 : Int)-1) * 799563977696367581264213 < (-41931087725259891647716 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-41931087725259891647716 : Int) * 1099511627776 ≤ (-57661075042 : Int) * 799563977696367581264213 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G036082E0AtanRatio) = N3.frac (-57661075042) 1099511627776 := root129_rup_cert (-57661075042 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G036082E0AtanUp = N3.frac (-28830537521) (549755813888) := by simp only [q11EdgeS005G036082E0AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-57661075042 : Int) * 549755813888 = (-28830537521 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G036082E0AtanRatio) = q11EdgeS005G036082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G036082E0AtanH0 : Rat := ((812664258130820305959140276705665433711113898409004978743429084545913175093641092231350682217673703751437970719228767453703 : Rat) / (315 * 2 ^ 400))
def q11EdgeS005G036082E0AtanH1 : Rat := ((223909276254724984161870195393711490061308283071329596520226266172081377664271559445183348844619313 : Rat) / (315 * 2 ^ 320))
def q11EdgeS005G036082E0AtanH2 : Rat := ((111093167761204621437653899155896239122788495502116128073869835333611287383 : Rat) / (315 * 2 ^ 240))
def q11EdgeS005G036082E0AtanH3 : Rat := ((13125441994564649228469376542721615577521702603949 : Rat) / (63 * 2 ^ 160))
def q11EdgeS005G036082E0AtanH4 : Rat := ((1206205529053171874972845 : Rat) / (9 * 2 ^ 80))
def q11EdgeS005G036082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G036082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G036082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G036082E0AtanP1 : Rat := ((3324799575114477451849 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G036082E0AtanP2 : Rat := ((11054292214681409791522381415331840113518801 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G036082E0AtanP3 : Rat := ((36753306058564027239985418992967641040274724516261490235433713049 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G036082E0AtanP4 : Rat := ((122197376367566027702402767476464696089687505151711449369178723651907000734198180477601 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G036082E0AtanP5 : Rat := ((406281785026987416958579118246203656976888509498576157341741425382005002742123259531276281672822980300534249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G036082E0AtanP6 : Rat := ((1350805506234479230916784366139257291116691357671868938286919652056133097626862352019690608920396744798165997247399260038872876401 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G036082E0AtanH6_exact : hsum (-q11EdgeS005G036082E0AtanDown ^ 2) 6 0 = q11EdgeS005G036082E0AtanH6 := by
  have hBridge1 : q11EdgeS005G036082E0AtanDown = N3.frac (-57661075043) (1099511627776) := by simp only [q11EdgeS005G036082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-57661075043 : Int) * (-57661075043 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3324799575114477451849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G036082E0AtanDown * q11EdgeS005G036082E0AtanDown) = N3.frac (3324799575114477451849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082E0AtanDown ^ 2) = (q11EdgeS005G036082E0AtanDown * q11EdgeS005G036082E0AtanDown) := pow_two q11EdgeS005G036082E0AtanDown
  have hBridge8 : (q11EdgeS005G036082E0AtanDown ^ 2) = N3.frac (3324799575114477451849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082E0AtanDown ^ 2)) = N3.frac (-3324799575114477451849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3324799575114477451849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082E0AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G036082E0AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G036082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G036082E0AtanH5_exact : hsum (-q11EdgeS005G036082E0AtanDown ^ 2) 5 1 = q11EdgeS005G036082E0AtanH5 := by
  have hBridge1 : q11EdgeS005G036082E0AtanDown = N3.frac (-57661075043) (1099511627776) := by simp only [q11EdgeS005G036082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-57661075043 : Int) * (-57661075043 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3324799575114477451849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G036082E0AtanDown * q11EdgeS005G036082E0AtanDown) = N3.frac (3324799575114477451849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082E0AtanDown ^ 2) = (q11EdgeS005G036082E0AtanDown * q11EdgeS005G036082E0AtanDown) := pow_two q11EdgeS005G036082E0AtanDown
  have hBridge8 : (q11EdgeS005G036082E0AtanDown ^ 2) = N3.frac (3324799575114477451849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082E0AtanDown ^ 2)) = N3.frac (-3324799575114477451849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3324799575114477451849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082E0AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G036082E0AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G036082E0AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G036082E0AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-3324799575114477451849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G036082E0AtanDown ^ 2)) * q11EdgeS005G036082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G036082E0AtanDown ^ 2)) * q11EdgeS005G036082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G036082E0AtanDown ^ 2)) * q11EdgeS005G036082E0AtanH6)) = q11EdgeS005G036082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G036082E0AtanDown ^ 2) 5 0 q11EdgeS005G036082E0AtanH6 q11EdgeS005G036082E0AtanH5 q11EdgeS005G036082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d1eaea84050114ae : q11EdgeS005G036082E0AtanH4 = N3.frac (1206205529053171874972845) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G036082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082E0AtanH4_exact : hsum (-q11EdgeS005G036082E0AtanDown ^ 2) 4 2 = q11EdgeS005G036082E0AtanH4 := by
  have hBridge1 : q11EdgeS005G036082E0AtanDown = N3.frac (-57661075043) (1099511627776) := by simp only [q11EdgeS005G036082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-57661075043 : Int) * (-57661075043 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3324799575114477451849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G036082E0AtanDown * q11EdgeS005G036082E0AtanDown) = N3.frac (3324799575114477451849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082E0AtanDown ^ 2) = (q11EdgeS005G036082E0AtanDown * q11EdgeS005G036082E0AtanDown) := pow_two q11EdgeS005G036082E0AtanDown
  have hBridge8 : (q11EdgeS005G036082E0AtanDown ^ 2) = N3.frac (3324799575114477451849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082E0AtanDown ^ 2)) = N3.frac (-3324799575114477451849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3324799575114477451849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082E0AtanH4 = N3.frac (1206205529053171874972845) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d1eaea84050114ae
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G036082E0AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G036082E0AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-3324799575114477451849 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-302254506828588859259 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G036082E0AtanDown ^ 2)) * q11EdgeS005G036082E0AtanH5) = N3.frac (-302254506828588859259) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-302254506828588859259 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1206205529053171874972845 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G036082E0AtanDown ^ 2)) * q11EdgeS005G036082E0AtanH5)) = N3.frac (1206205529053171874972845) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1206205529053171874972845 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1206205529053171874972845 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G036082E0AtanDown ^ 2)) * q11EdgeS005G036082E0AtanH5)) = q11EdgeS005G036082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G036082E0AtanDown ^ 2) 4 1 q11EdgeS005G036082E0AtanH5 q11EdgeS005G036082E0AtanH4 q11EdgeS005G036082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_90dce6093ec121eb : q11EdgeS005G036082E0AtanH3 = N3.frac (13125441994564649228469376542721615577521702603949) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G036082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082E0AtanH3_exact : hsum (-q11EdgeS005G036082E0AtanDown ^ 2) 3 3 = q11EdgeS005G036082E0AtanH3 := by
  have hBridge1 : q11EdgeS005G036082E0AtanDown = N3.frac (-57661075043) (1099511627776) := by simp only [q11EdgeS005G036082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-57661075043 : Int) * (-57661075043 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3324799575114477451849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G036082E0AtanDown * q11EdgeS005G036082E0AtanDown) = N3.frac (3324799575114477451849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082E0AtanDown ^ 2) = (q11EdgeS005G036082E0AtanDown * q11EdgeS005G036082E0AtanDown) := pow_two q11EdgeS005G036082E0AtanDown
  have hBridge8 : (q11EdgeS005G036082E0AtanDown ^ 2) = N3.frac (3324799575114477451849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082E0AtanDown ^ 2)) = N3.frac (-3324799575114477451849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3324799575114477451849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082E0AtanH3 = N3.frac (13125441994564649228469376542721615577521702603949) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_90dce6093ec121eb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G036082E0AtanH4 = N3.frac (1206205529053171874972845) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d1eaea84050114ae
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-3324799575114477451849 : Int) * (1206205529053171874972845 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-4010391630496719337683850246418799911670040405 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G036082E0AtanDown ^ 2)) * q11EdgeS005G036082E0AtanH4) = N3.frac (-4010391630496719337683850246418799911670040405) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-4010391630496719337683850246418799911670040405 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13125441994564649228469376542721615577521702603949 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G036082E0AtanDown ^ 2)) * q11EdgeS005G036082E0AtanH4)) = N3.frac (13125441994564649228469376542721615577521702603949) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13125441994564649228469376542721615577521702603949 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13125441994564649228469376542721615577521702603949 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G036082E0AtanDown ^ 2)) * q11EdgeS005G036082E0AtanH4)) = q11EdgeS005G036082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G036082E0AtanDown ^ 2) 3 2 q11EdgeS005G036082E0AtanH4 q11EdgeS005G036082E0AtanH3 q11EdgeS005G036082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_860903de1ff314eb : q11EdgeS005G036082E0AtanH2 = N3.frac (111093167761204621437653899155896239122788495502116128073869835333611287383) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G036082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082E0AtanH2_exact : hsum (-q11EdgeS005G036082E0AtanDown ^ 2) 2 4 = q11EdgeS005G036082E0AtanH2 := by
  have hBridge1 : q11EdgeS005G036082E0AtanDown = N3.frac (-57661075043) (1099511627776) := by simp only [q11EdgeS005G036082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-57661075043 : Int) * (-57661075043 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3324799575114477451849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G036082E0AtanDown * q11EdgeS005G036082E0AtanDown) = N3.frac (3324799575114477451849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082E0AtanDown ^ 2) = (q11EdgeS005G036082E0AtanDown * q11EdgeS005G036082E0AtanDown) := pow_two q11EdgeS005G036082E0AtanDown
  have hBridge8 : (q11EdgeS005G036082E0AtanDown ^ 2) = N3.frac (3324799575114477451849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082E0AtanDown ^ 2)) = N3.frac (-3324799575114477451849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3324799575114477451849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082E0AtanH2 = N3.frac (111093167761204621437653899155896239122788495502116128073869835333611287383) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_860903de1ff314eb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G036082E0AtanH3 = N3.frac (13125441994564649228469376542721615577521702603949) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_90dce6093ec121eb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-3324799575114477451849 : Int) * (13125441994564649228469376542721615577521702603949 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-43639463966718265218768678181525474868598000209573257558271069564751701 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G036082E0AtanDown ^ 2)) * q11EdgeS005G036082E0AtanH3) = N3.frac (-43639463966718265218768678181525474868598000209573257558271069564751701) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-43639463966718265218768678181525474868598000209573257558271069564751701 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (111093167761204621437653899155896239122788495502116128073869835333611287383 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G036082E0AtanDown ^ 2)) * q11EdgeS005G036082E0AtanH3)) = N3.frac (111093167761204621437653899155896239122788495502116128073869835333611287383) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (111093167761204621437653899155896239122788495502116128073869835333611287383 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (111093167761204621437653899155896239122788495502116128073869835333611287383 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G036082E0AtanDown ^ 2)) * q11EdgeS005G036082E0AtanH3)) = q11EdgeS005G036082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G036082E0AtanDown ^ 2) 2 3 q11EdgeS005G036082E0AtanH3 q11EdgeS005G036082E0AtanH2 q11EdgeS005G036082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9331aa1199692007 : q11EdgeS005G036082E0AtanH1 = N3.frac (223909276254724984161870195393711490061308283071329596520226266172081377664271559445183348844619313) (((315 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G036082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082E0AtanH1_exact : hsum (-q11EdgeS005G036082E0AtanDown ^ 2) 1 5 = q11EdgeS005G036082E0AtanH1 := by
  have hBridge1 : q11EdgeS005G036082E0AtanDown = N3.frac (-57661075043) (1099511627776) := by simp only [q11EdgeS005G036082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-57661075043 : Int) * (-57661075043 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3324799575114477451849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G036082E0AtanDown * q11EdgeS005G036082E0AtanDown) = N3.frac (3324799575114477451849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082E0AtanDown ^ 2) = (q11EdgeS005G036082E0AtanDown * q11EdgeS005G036082E0AtanDown) := pow_two q11EdgeS005G036082E0AtanDown
  have hBridge8 : (q11EdgeS005G036082E0AtanDown ^ 2) = N3.frac (3324799575114477451849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082E0AtanDown ^ 2)) = N3.frac (-3324799575114477451849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3324799575114477451849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082E0AtanH1 = N3.frac (223909276254724984161870195393711490061308283071329596520226266172081377664271559445183348844619313) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9331aa1199692007
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G036082E0AtanH2 = N3.frac (111093167761204621437653899155896239122788495502116128073869835333611287383) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_860903de1ff314eb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-3324799575114477451849 : Int) * (111093167761204621437653899155896239122788495502116128073869835333611287383 : Int) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (-369362516970574489607083754091481971975691776118944324213102649251693542695698307227670283721167 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G036082E0AtanDown ^ 2)) * q11EdgeS005G036082E0AtanH2) = N3.frac (-369362516970574489607083754091481971975691776118944324213102649251693542695698307227670283721167) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 320 : Nat) : Int) + (-369362516970574489607083754091481971975691776118944324213102649251693542695698307227670283721167 : Int) * 3) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (223909276254724984161870195393711490061308283071329596520226266172081377664271559445183348844619313 : Int) * 3 * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G036082E0AtanDown ^ 2)) * q11EdgeS005G036082E0AtanH2)) = N3.frac (223909276254724984161870195393711490061308283071329596520226266172081377664271559445183348844619313) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (223909276254724984161870195393711490061308283071329596520226266172081377664271559445183348844619313 : Int) * ((315 * 2 ^ 320 : Nat) : Int) = (223909276254724984161870195393711490061308283071329596520226266172081377664271559445183348844619313 : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G036082E0AtanDown ^ 2)) * q11EdgeS005G036082E0AtanH2)) = q11EdgeS005G036082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G036082E0AtanDown ^ 2) 1 4 q11EdgeS005G036082E0AtanH2 q11EdgeS005G036082E0AtanH1 q11EdgeS005G036082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2bf0e40cded07601 : q11EdgeS005G036082E0AtanH0 = N3.frac (812664258130820305959140276705665433711113898409004978743429084545913175093641092231350682217673703751437970719228767453703) (((315 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G036082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082E0AtanH0_exact : hsum (-q11EdgeS005G036082E0AtanDown ^ 2) 0 6 = q11EdgeS005G036082E0AtanH0 := by
  have hBridge1 : q11EdgeS005G036082E0AtanDown = N3.frac (-57661075043) (1099511627776) := by simp only [q11EdgeS005G036082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-57661075043 : Int) * (-57661075043 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3324799575114477451849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G036082E0AtanDown * q11EdgeS005G036082E0AtanDown) = N3.frac (3324799575114477451849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082E0AtanDown ^ 2) = (q11EdgeS005G036082E0AtanDown * q11EdgeS005G036082E0AtanDown) := pow_two q11EdgeS005G036082E0AtanDown
  have hBridge8 : (q11EdgeS005G036082E0AtanDown ^ 2) = N3.frac (3324799575114477451849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082E0AtanDown ^ 2)) = N3.frac (-3324799575114477451849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3324799575114477451849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082E0AtanH0 = N3.frac (812664258130820305959140276705665433711113898409004978743429084545913175093641092231350682217673703751437970719228767453703) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2bf0e40cded07601
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G036082E0AtanH1 = N3.frac (223909276254724984161870195393711490061308283071329596520226266172081377664271559445183348844619313) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9331aa1199692007
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-3324799575114477451849 : Int) * (223909276254724984161870195393711490061308283071329596520226266172081377664271559445183348844619313 : Int) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (-744453466555899782474262475283306702743426332200427798228612764390825841663884076987604065569713150871528452186692959737 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G036082E0AtanDown ^ 2)) * q11EdgeS005G036082E0AtanH1) = N3.frac (-744453466555899782474262475283306702743426332200427798228612764390825841663884076987604065569713150871528452186692959737) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 400 : Nat) : Int) + (-744453466555899782474262475283306702743426332200427798228612764390825841663884076987604065569713150871528452186692959737 : Int) * 1) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (812664258130820305959140276705665433711113898409004978743429084545913175093641092231350682217673703751437970719228767453703 : Int) * 1 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G036082E0AtanDown ^ 2)) * q11EdgeS005G036082E0AtanH1)) = N3.frac (812664258130820305959140276705665433711113898409004978743429084545913175093641092231350682217673703751437970719228767453703) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (812664258130820305959140276705665433711113898409004978743429084545913175093641092231350682217673703751437970719228767453703 : Int) * ((315 * 2 ^ 400 : Nat) : Int) = (812664258130820305959140276705665433711113898409004978743429084545913175093641092231350682217673703751437970719228767453703 : Int) * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G036082E0AtanDown ^ 2)) * q11EdgeS005G036082E0AtanH1)) = q11EdgeS005G036082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G036082E0AtanDown ^ 2) 0 5 q11EdgeS005G036082E0AtanH1 q11EdgeS005G036082E0AtanH0 q11EdgeS005G036082E0AtanH1_exact hBridge33
theorem q11EdgeS005G036082E0AtanP0_exact : (q11EdgeS005G036082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G036082E0AtanP0 := by
  have hBridge1 : q11EdgeS005G036082E0AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G036082E0AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G036082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_43124f2a79745dd4 : q11EdgeS005G036082E0AtanP1 = N3.frac (3324799575114477451849) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G036082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082E0AtanP1_exact : (q11EdgeS005G036082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G036082E0AtanP1 := by
  have hBridge1 : q11EdgeS005G036082E0AtanP1 = N3.frac (3324799575114477451849) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_43124f2a79745dd4
  have hBridge2 : q11EdgeS005G036082E0AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G036082E0AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082E0AtanDown = N3.frac (-57661075043) (1099511627776) := by simp only [q11EdgeS005G036082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-57661075043 : Int) * (-57661075043 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3324799575114477451849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G036082E0AtanDown * q11EdgeS005G036082E0AtanDown) = N3.frac (3324799575114477451849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082E0AtanDown ^ 2) = (q11EdgeS005G036082E0AtanDown * q11EdgeS005G036082E0AtanDown) := pow_two q11EdgeS005G036082E0AtanDown
  have hBridge10 : (q11EdgeS005G036082E0AtanDown ^ 2) = N3.frac (3324799575114477451849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3324799575114477451849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3324799575114477451849 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G036082E0AtanP0 * (q11EdgeS005G036082E0AtanDown ^ 2)) = N3.frac (3324799575114477451849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3324799575114477451849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3324799575114477451849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082E0AtanP0 * (q11EdgeS005G036082E0AtanDown ^ 2)) = q11EdgeS005G036082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082E0AtanDown ^ 2) 0 q11EdgeS005G036082E0AtanP0 q11EdgeS005G036082E0AtanP1 q11EdgeS005G036082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e7656e295c333a9f : q11EdgeS005G036082E0AtanP2 = N3.frac (11054292214681409791522381415331840113518801) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G036082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082E0AtanP2_exact : (q11EdgeS005G036082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G036082E0AtanP2 := by
  have hBridge1 : q11EdgeS005G036082E0AtanP2 = N3.frac (11054292214681409791522381415331840113518801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e7656e295c333a9f
  have hBridge2 : q11EdgeS005G036082E0AtanP1 = N3.frac (3324799575114477451849) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_43124f2a79745dd4
  have hBridge3 : q11EdgeS005G036082E0AtanDown = N3.frac (-57661075043) (1099511627776) := by simp only [q11EdgeS005G036082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-57661075043 : Int) * (-57661075043 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3324799575114477451849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G036082E0AtanDown * q11EdgeS005G036082E0AtanDown) = N3.frac (3324799575114477451849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082E0AtanDown ^ 2) = (q11EdgeS005G036082E0AtanDown * q11EdgeS005G036082E0AtanDown) := pow_two q11EdgeS005G036082E0AtanDown
  have hBridge10 : (q11EdgeS005G036082E0AtanDown ^ 2) = N3.frac (3324799575114477451849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3324799575114477451849 : Int) * (3324799575114477451849 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (11054292214681409791522381415331840113518801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G036082E0AtanP1 * (q11EdgeS005G036082E0AtanDown ^ 2)) = N3.frac (11054292214681409791522381415331840113518801) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11054292214681409791522381415331840113518801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (11054292214681409791522381415331840113518801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082E0AtanP1 * (q11EdgeS005G036082E0AtanDown ^ 2)) = q11EdgeS005G036082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082E0AtanDown ^ 2) 1 q11EdgeS005G036082E0AtanP1 q11EdgeS005G036082E0AtanP2 q11EdgeS005G036082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_524beb0b0d05a080 : q11EdgeS005G036082E0AtanP3 = N3.frac (36753306058564027239985418992967641040274724516261490235433713049) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G036082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082E0AtanP3_exact : (q11EdgeS005G036082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G036082E0AtanP3 := by
  have hBridge1 : q11EdgeS005G036082E0AtanP3 = N3.frac (36753306058564027239985418992967641040274724516261490235433713049) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_524beb0b0d05a080
  have hBridge2 : q11EdgeS005G036082E0AtanP2 = N3.frac (11054292214681409791522381415331840113518801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e7656e295c333a9f
  have hBridge3 : q11EdgeS005G036082E0AtanDown = N3.frac (-57661075043) (1099511627776) := by simp only [q11EdgeS005G036082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-57661075043 : Int) * (-57661075043 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3324799575114477451849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G036082E0AtanDown * q11EdgeS005G036082E0AtanDown) = N3.frac (3324799575114477451849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082E0AtanDown ^ 2) = (q11EdgeS005G036082E0AtanDown * q11EdgeS005G036082E0AtanDown) := pow_two q11EdgeS005G036082E0AtanDown
  have hBridge10 : (q11EdgeS005G036082E0AtanDown ^ 2) = N3.frac (3324799575114477451849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11054292214681409791522381415331840113518801 : Int) * (3324799575114477451849 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (36753306058564027239985418992967641040274724516261490235433713049 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G036082E0AtanP2 * (q11EdgeS005G036082E0AtanDown ^ 2)) = N3.frac (36753306058564027239985418992967641040274724516261490235433713049) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (36753306058564027239985418992967641040274724516261490235433713049 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (36753306058564027239985418992967641040274724516261490235433713049 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082E0AtanP2 * (q11EdgeS005G036082E0AtanDown ^ 2)) = q11EdgeS005G036082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082E0AtanDown ^ 2) 2 q11EdgeS005G036082E0AtanP2 q11EdgeS005G036082E0AtanP3 q11EdgeS005G036082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d7f8274f0d18a8d0 : q11EdgeS005G036082E0AtanP4 = N3.frac (122197376367566027702402767476464696089687505151711449369178723651907000734198180477601) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G036082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082E0AtanP4_exact : (q11EdgeS005G036082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G036082E0AtanP4 := by
  have hBridge1 : q11EdgeS005G036082E0AtanP4 = N3.frac (122197376367566027702402767476464696089687505151711449369178723651907000734198180477601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d7f8274f0d18a8d0
  have hBridge2 : q11EdgeS005G036082E0AtanP3 = N3.frac (36753306058564027239985418992967641040274724516261490235433713049) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_524beb0b0d05a080
  have hBridge3 : q11EdgeS005G036082E0AtanDown = N3.frac (-57661075043) (1099511627776) := by simp only [q11EdgeS005G036082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-57661075043 : Int) * (-57661075043 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3324799575114477451849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G036082E0AtanDown * q11EdgeS005G036082E0AtanDown) = N3.frac (3324799575114477451849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082E0AtanDown ^ 2) = (q11EdgeS005G036082E0AtanDown * q11EdgeS005G036082E0AtanDown) := pow_two q11EdgeS005G036082E0AtanDown
  have hBridge10 : (q11EdgeS005G036082E0AtanDown ^ 2) = N3.frac (3324799575114477451849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (36753306058564027239985418992967641040274724516261490235433713049 : Int) * (3324799575114477451849 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (122197376367566027702402767476464696089687505151711449369178723651907000734198180477601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G036082E0AtanP3 * (q11EdgeS005G036082E0AtanDown ^ 2)) = N3.frac (122197376367566027702402767476464696089687505151711449369178723651907000734198180477601) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (122197376367566027702402767476464696089687505151711449369178723651907000734198180477601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (122197376367566027702402767476464696089687505151711449369178723651907000734198180477601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082E0AtanP3 * (q11EdgeS005G036082E0AtanDown ^ 2)) = q11EdgeS005G036082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082E0AtanDown ^ 2) 3 q11EdgeS005G036082E0AtanP3 q11EdgeS005G036082E0AtanP4 q11EdgeS005G036082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b5786597cd0c39d6 : q11EdgeS005G036082E0AtanP5 = N3.frac (406281785026987416958579118246203656976888509498576157341741425382005002742123259531276281672822980300534249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G036082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082E0AtanP5_exact : (q11EdgeS005G036082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G036082E0AtanP5 := by
  have hBridge1 : q11EdgeS005G036082E0AtanP5 = N3.frac (406281785026987416958579118246203656976888509498576157341741425382005002742123259531276281672822980300534249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b5786597cd0c39d6
  have hBridge2 : q11EdgeS005G036082E0AtanP4 = N3.frac (122197376367566027702402767476464696089687505151711449369178723651907000734198180477601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d7f8274f0d18a8d0
  have hBridge3 : q11EdgeS005G036082E0AtanDown = N3.frac (-57661075043) (1099511627776) := by simp only [q11EdgeS005G036082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-57661075043 : Int) * (-57661075043 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3324799575114477451849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G036082E0AtanDown * q11EdgeS005G036082E0AtanDown) = N3.frac (3324799575114477451849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082E0AtanDown ^ 2) = (q11EdgeS005G036082E0AtanDown * q11EdgeS005G036082E0AtanDown) := pow_two q11EdgeS005G036082E0AtanDown
  have hBridge10 : (q11EdgeS005G036082E0AtanDown ^ 2) = N3.frac (3324799575114477451849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (122197376367566027702402767476464696089687505151711449369178723651907000734198180477601 : Int) * (3324799575114477451849 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (406281785026987416958579118246203656976888509498576157341741425382005002742123259531276281672822980300534249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G036082E0AtanP4 * (q11EdgeS005G036082E0AtanDown ^ 2)) = N3.frac (406281785026987416958579118246203656976888509498576157341741425382005002742123259531276281672822980300534249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (406281785026987416958579118246203656976888509498576157341741425382005002742123259531276281672822980300534249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (406281785026987416958579118246203656976888509498576157341741425382005002742123259531276281672822980300534249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082E0AtanP4 * (q11EdgeS005G036082E0AtanDown ^ 2)) = q11EdgeS005G036082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082E0AtanDown ^ 2) 4 q11EdgeS005G036082E0AtanP4 q11EdgeS005G036082E0AtanP5 q11EdgeS005G036082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a95ba84b9c8d6a0e : q11EdgeS005G036082E0AtanP6 = N3.frac (1350805506234479230916784366139257291116691357671868938286919652056133097626862352019690608920396744798165997247399260038872876401) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G036082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082E0AtanP6_exact : (q11EdgeS005G036082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G036082E0AtanP6 := by
  have hBridge1 : q11EdgeS005G036082E0AtanP6 = N3.frac (1350805506234479230916784366139257291116691357671868938286919652056133097626862352019690608920396744798165997247399260038872876401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a95ba84b9c8d6a0e
  have hBridge2 : q11EdgeS005G036082E0AtanP5 = N3.frac (406281785026987416958579118246203656976888509498576157341741425382005002742123259531276281672822980300534249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b5786597cd0c39d6
  have hBridge3 : q11EdgeS005G036082E0AtanDown = N3.frac (-57661075043) (1099511627776) := by simp only [q11EdgeS005G036082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-57661075043 : Int) * (-57661075043 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3324799575114477451849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G036082E0AtanDown * q11EdgeS005G036082E0AtanDown) = N3.frac (3324799575114477451849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082E0AtanDown ^ 2) = (q11EdgeS005G036082E0AtanDown * q11EdgeS005G036082E0AtanDown) := pow_two q11EdgeS005G036082E0AtanDown
  have hBridge10 : (q11EdgeS005G036082E0AtanDown ^ 2) = N3.frac (3324799575114477451849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (406281785026987416958579118246203656976888509498576157341741425382005002742123259531276281672822980300534249 : Int) * (3324799575114477451849 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1350805506234479230916784366139257291116691357671868938286919652056133097626862352019690608920396744798165997247399260038872876401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G036082E0AtanP5 * (q11EdgeS005G036082E0AtanDown ^ 2)) = N3.frac (1350805506234479230916784366139257291116691357671868938286919652056133097626862352019690608920396744798165997247399260038872876401) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1350805506234479230916784366139257291116691357671868938286919652056133097626862352019690608920396744798165997247399260038872876401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1350805506234479230916784366139257291116691357671868938286919652056133097626862352019690608920396744798165997247399260038872876401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082E0AtanP5 * (q11EdgeS005G036082E0AtanDown ^ 2)) = q11EdgeS005G036082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082E0AtanDown ^ 2) 5 q11EdgeS005G036082E0AtanP5 q11EdgeS005G036082E0AtanP6 q11EdgeS005G036082E0AtanP5_exact hBridge19
def q11EdgeS005G036082E0AtanSeries : QI := ⟨((-56649169554661413669584557730722818831620955833387770276410978422555907921077110268327220116976651329221332092722039056814926759545386233985360329888719627269 : Rat) / (315 * 2 ^ 520)), ((-56649169553678059101619210332078837905151009581762439064579534349271517248612791156161450245493383042411441875740693070574702341523419590800568006474576763899 : Rat) / (315 * 2 ^ 520))⟩
def q11EdgeS005G036082E0AtanShifted : QI := ⟨((60950074494380403515498858475971447670240148923988363788703758167619928291570559934276471554571050099703888124558962693820660134204305077102990731264219472388706814250986763 : Rat) / (30040740966796875 * 2 ^ 520)), ((60950074494474183515140901878654186160972303353183829891642541825939111762720380939810404519169553128098510294090358136654479388799692047463330757788200398403652837186458357 : Rat) / (30040740966796875 * 2 ^ 520))⟩
def q11EdgeS005G036082E0AtanPositive : QI := ⟨((60950074494380403515498858475971447670240148923988363788703758167619928291570559934276471554571050099703888124558962693820660134204305077102990731264219472388706814250986763 : Rat) / (30040740966796875 * 2 ^ 520)), ((60950074494474183515140901878654186160972303353183829891642541825939111762720380939810404519169553128098510294090358136654479388799692047463330757788200398403652837186458357 : Rat) / (30040740966796875 * 2 ^ 520))⟩
def q11EdgeS005G036082E0AtanValue : QI := ⟨((-324964324763 : Rat) / 549755813888), ((-162482162381 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_ef529813cb0f5a3b : q11EdgeS005G036082E0AtanSeries.lo = N3.frac (-56649169554661413669584557730722818831620955833387770276410978422555907921077110268327220116976651329221332092722039056814926759545386233985360329888719627269) (((315 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G036082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_67e0929c08fa7d4b : q11EdgeS005G036082E0AtanSeries.hi = N3.frac (-56649169553678059101619210332078837905151009581762439064579534349271517248612791156161450245493383042411441875740693070574702341523419590800568006474576763899) (((315 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G036082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082E0AtanSeries_exact : atser q11EdgeS005G036082E0AtanRatio = q11EdgeS005G036082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G036082E0AtanRatio q11EdgeS005G036082E0AtanDown q11EdgeS005G036082E0AtanUp q11EdgeS005G036082E0AtanH0 q11EdgeS005G036082E0AtanP6 q11EdgeS005G036082E0AtanSeries
    q11EdgeS005G036082E0AtanDown_exact q11EdgeS005G036082E0AtanUp_exact q11EdgeS005G036082E0AtanH0_exact q11EdgeS005G036082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082E0AtanDown = N3.frac (-57661075043) (1099511627776) := by simp only [q11EdgeS005G036082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G036082E0AtanUp = N3.frac (-28830537521) (549755813888) := by simp only [q11EdgeS005G036082E0AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G036082E0AtanH0 = N3.frac (812664258130820305959140276705665433711113898409004978743429084545913175093641092231350682217673703751437970719228767453703) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2bf0e40cded07601
  have hBridge7 : q11EdgeS005G036082E0AtanP6 = N3.frac (1350805506234479230916784366139257291116691357671868938286919652056133097626862352019690608920396744798165997247399260038872876401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a95ba84b9c8d6a0e
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-57661075043 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G036082E0AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (-57661075043 : Int) * (812664258130820305959140276705665433711113898409004978743429084545913175093641092231350682217673703751437970719228767453703 : Int) * (((315 * 2 ^ 440 : Nat) : Int) : Int) = (-46859094772845152573058207586889159396467680479281914386285484287150691168036837571260396004602529092899415448801086643232364711234229 : Int) * 1099511627776 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G036082E0AtanDown * q11EdgeS005G036082E0AtanH0) = N3.frac (-46859094772845152573058207586889159396467680479281914386285484287150691168036837571260396004602529092899415448801086643232364711234229) (((315 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G036082E0AtanDown) = N3.frac (57661075043) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-57661075043) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (57661075043 : Int) * (1350805506234479230916784366139257291116691357671868938286919652056133097626862352019690608920396744798165997247399260038872876401 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (77888897663483911287917629024204902851364437644587188620622809922520139790658555292438862814601361915139969456053220169684120023295324760243 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G036082E0AtanDown) * q11EdgeS005G036082E0AtanP6) = N3.frac (77888897663483911287917629024204902851364437644587188620622809922520139790658555292438862814601361915139969456053220169684120023295324760243) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (77888897663483911287917629024204902851364437644587188620622809922520139790658555292438862814601361915139969456053220169684120023295324760243 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (5991453666421839329839817617246530988566495203429783740047908455578472291589119637879912524200104762703074573542555397668009232561178827711 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G036082E0AtanDown) * q11EdgeS005G036082E0AtanP6) / (13 : Rat)) = N3.frac (5991453666421839329839817617246530988566495203429783740047908455578472291589119637879912524200104762703074573542555397668009232561178827711) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((315 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt33 : ((-46859094772845152573058207586889159396467680479281914386285484287150691168036837571260396004602529092899415448801086643232364711234229 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (5991453666421839329839817617246530988566495203429783740047908455578472291589119637879912524200104762703074573542555397668009232561178827711 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((315 * 2 ^ 520 : Nat) : Int) : Int) = (-56649169554661413669584557730722818831620955833387770276410978422555907921077110268327220116976651329221332092722039056814926759545386233985360329888719627269 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G036082E0AtanDown * q11EdgeS005G036082E0AtanH0) - (((-q11EdgeS005G036082E0AtanDown) * q11EdgeS005G036082E0AtanP6) / (13 : Rat))) = N3.frac (-56649169554661413669584557730722818831620955833387770276410978422555907921077110268327220116976651329221332092722039056814926759545386233985360329888719627269) (((315 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt36 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((315 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt38 : ((-46859094772845152573058207586889159396467680479281914386285484287150691168036837571260396004602529092899415448801086643232364711234229 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (5991453666421839329839817617246530988566495203429783740047908455578472291589119637879912524200104762703074573542555397668009232561178827711 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((315 * 2 ^ 520 : Nat) : Int) : Int) = (-56649169554661409894968747884964041032535856968073247479519000261792151690894783253889676415831279464876441846656038553877945427735485703139543816346058169339 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G036082E0AtanDown * q11EdgeS005G036082E0AtanH0) + (((-q11EdgeS005G036082E0AtanDown) * q11EdgeS005G036082E0AtanP6) / (13 : Rat))) = N3.frac (-56649169554661409894968747884964041032535856968073247479519000261792151690894783253889676415831279464876441846656038553877945427735485703139543816346058169339) (((315 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-28830537521 : Int) * 1099511627776 - (-57661075043 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G036082E0AtanUp - q11EdgeS005G036082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((315 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((315 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt48 : ((-56649169554661409894968747884964041032535856968073247479519000261792151690894783253889676415831279464876441846656038553877945427735485703139543816346058169339 : Int) * 1099511627776 + (1 : Int) * ((315 * 2 ^ 520 : Nat) : Int)) * (((315 * 2 ^ 520 : Nat) : Int) : Int) = (-56649169553678059101619210332078837905151009581762439064579534349271517248612791156161450245493383042411441875740693070574702341523419590800568006474576763899 : Int) * ((315 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G036082E0AtanDown * q11EdgeS005G036082E0AtanH0) + (((-q11EdgeS005G036082E0AtanDown) * q11EdgeS005G036082E0AtanP6) / (13 : Rat))) + (q11EdgeS005G036082E0AtanUp - q11EdgeS005G036082E0AtanDown)) = N3.frac (-56649169553678059101619210332078837905151009581762439064579534349271517248612791156161450245493383042411441875740693070574702341523419590800568006474576763899) (((315 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G036082E0AtanSeries.lo = N3.frac (-56649169554661413669584557730722818831620955833387770276410978422555907921077110268327220116976651329221332092722039056814926759545386233985360329888719627269) (((315 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ef529813cb0f5a3b
  have hBridge53 : q11EdgeS005G036082E0AtanSeries.hi = N3.frac (-56649169553678059101619210332078837905151009581762439064579534349271517248612791156161450245493383042411441875740693070574702341523419590800568006474576763899) (((315 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_67e0929c08fa7d4b
  have hInt54 : (((315 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt55 : (((315 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt56 : (-56649169554661413669584557730722818831620955833387770276410978422555907921077110268327220116976651329221332092722039056814926759545386233985360329888719627269 : Int) * ((315 * 2 ^ 520 : Nat) : Int) = (-56649169554661413669584557730722818831620955833387770276410978422555907921077110268327220116976651329221332092722039056814926759545386233985360329888719627269 : Int) * ((315 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G036082E0AtanDown * q11EdgeS005G036082E0AtanH0) - (((-q11EdgeS005G036082E0AtanDown) * q11EdgeS005G036082E0AtanP6) / (13 : Rat))) = q11EdgeS005G036082E0AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((315 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt59 : (((315 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt60 : (-56649169553678059101619210332078837905151009581762439064579534349271517248612791156161450245493383042411441875740693070574702341523419590800568006474576763899 : Int) * ((315 * 2 ^ 520 : Nat) : Int) = (-56649169553678059101619210332078837905151009581762439064579534349271517248612791156161450245493383042411441875740693070574702341523419590800568006474576763899 : Int) * ((315 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G036082E0AtanDown * q11EdgeS005G036082E0AtanH0) + (((-q11EdgeS005G036082E0AtanDown) * q11EdgeS005G036082E0AtanP6) / (13 : Rat))) + (q11EdgeS005G036082E0AtanUp - q11EdgeS005G036082E0AtanDown)) = q11EdgeS005G036082E0AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_5488251129088e9b : q11EdgeS005G036082E0AtanShifted.lo = N3.frac (60950074494380403515498858475971447670240148923988363788703758167619928291570559934276471554571050099703888124558962693820660134204305077102990731264219472388706814250986763) (((30040740966796875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G036082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_83708bd06e2ae8c0 : q11EdgeS005G036082E0AtanShifted.hi = N3.frac (60950074494474183515140901878654186160972303353183829891642541825939111762720380939810404519169553128098510294090358136654479388799692047463330757788200398403652837186458357) (((30040740966796875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G036082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082E0AtanShifted_exact : atanS q11EdgeS005G036082E0AtanReduced = q11EdgeS005G036082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G036082E0AtanReduced q11EdgeS005G036082E0AtanRatio q11EdgeS005G036082E0AtanIndex q11EdgeS005G036082E0AtanSeries q11EdgeS005G036082E0AtanShifted
    q11EdgeS005G036082E0AtanIndex_exact q11EdgeS005G036082E0AtanRatio_exact q11EdgeS005G036082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G036082E0AtanSeries.lo = N3.frac (-56649169554661413669584557730722818831620955833387770276410978422555907921077110268327220116976651329221332092722039056814926759545386233985360329888719627269) (((315 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ef529813cb0f5a3b
  have hBridge9 : q11EdgeS005G036082E0AtanSeries.hi = N3.frac (-56649169553678059101619210332078837905151009581762439064579534349271517248612791156161450245493383042411441875740693070574702341523419590800568006474576763899) (((315 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_67e0929c08fa7d4b
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((315 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt12 : (((30040740966796875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 30040740966796875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 30040740966796874)
  have hInt13 : ((643501108793284386802 : Int) * ((315 * 2 ^ 520 : Nat) : Int) + (-56649169554661413669584557730722818831620955833387770276410978422555907921077110268327220116976651329221332092722039056814926759545386233985360329888719627269 : Int) * 1000000000000000000000) * (((30040740966796875 * 2 ^ 520 : Nat) : Int) : Int) = (60950074494380403515498858475971447670240148923988363788703758167619928291570559934276471554571050099703888124558962693820660134204305077102990731264219472388706814250986763 : Int) * 1000000000000000000000 * ((315 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G036082E0AtanSeries.lo) = N3.frac (60950074494380403515498858475971447670240148923988363788703758167619928291570559934276471554571050099703888124558962693820660134204305077102990731264219472388706814250986763) (((30040740966796875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((315 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt17 : (((30040740966796875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 30040740966796875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 30040740966796874)
  have hInt18 : ((643501108793284386803 : Int) * ((315 * 2 ^ 520 : Nat) : Int) + (-56649169553678059101619210332078837905151009581762439064579534349271517248612791156161450245493383042411441875740693070574702341523419590800568006474576763899 : Int) * 1000000000000000000000) * (((30040740966796875 * 2 ^ 520 : Nat) : Int) : Int) = (60950074494474183515140901878654186160972303353183829891642541825939111762720380939810404519169553128098510294090358136654479388799692047463330757788200398403652837186458357 : Int) * 1000000000000000000000 * ((315 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G036082E0AtanSeries.hi) = N3.frac (60950074494474183515140901878654186160972303353183829891642541825939111762720380939810404519169553128098510294090358136654479388799692047463330757788200398403652837186458357) (((30040740966796875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G036082E0AtanShifted.lo = N3.frac (60950074494380403515498858475971447670240148923988363788703758167619928291570559934276471554571050099703888124558962693820660134204305077102990731264219472388706814250986763) (((30040740966796875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5488251129088e9b
  have hBridge21 : q11EdgeS005G036082E0AtanShifted.hi = N3.frac (60950074494474183515140901878654186160972303353183829891642541825939111762720380939810404519169553128098510294090358136654479388799692047463330757788200398403652837186458357) (((30040740966796875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_83708bd06e2ae8c0
  have hInt22 : (((30040740966796875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 30040740966796875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 30040740966796874)
  have hInt23 : (((30040740966796875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 30040740966796875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 30040740966796874)
  have hInt24 : (60950074494380403515498858475971447670240148923988363788703758167619928291570559934276471554571050099703888124558962693820660134204305077102990731264219472388706814250986763 : Int) * ((30040740966796875 * 2 ^ 520 : Nat) : Int) = (60950074494380403515498858475971447670240148923988363788703758167619928291570559934276471554571050099703888124558962693820660134204305077102990731264219472388706814250986763 : Int) * ((30040740966796875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G036082E0AtanSeries.lo) = q11EdgeS005G036082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((30040740966796875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 30040740966796875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 30040740966796874)
  have hInt27 : (((30040740966796875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 30040740966796875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 30040740966796874)
  have hInt28 : (60950074494474183515140901878654186160972303353183829891642541825939111762720380939810404519169553128098510294090358136654479388799692047463330757788200398403652837186458357 : Int) * ((30040740966796875 * 2 ^ 520 : Nat) : Int) = (60950074494474183515140901878654186160972303353183829891642541825939111762720380939810404519169553128098510294090358136654479388799692047463330757788200398403652837186458357 : Int) * ((30040740966796875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G036082E0AtanSeries.hi) = q11EdgeS005G036082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G036082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_e0a0596d2586b5a5 : q11EdgeS005G036082E0AtanPositive.lo = N3.frac (60950074494380403515498858475971447670240148923988363788703758167619928291570559934276471554571050099703888124558962693820660134204305077102990731264219472388706814250986763) (((30040740966796875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G036082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f00eda7f240f652e : q11EdgeS005G036082E0AtanPositive.hi = N3.frac (60950074494474183515140901878654186160972303353183829891642541825939111762720380939810404519169553128098510294090358136654479388799692047463330757788200398403652837186458357) (((30040740966796875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G036082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082E0AtanPositive_exact : atanP q11EdgeS005G036082E0AtanMagnitude = q11EdgeS005G036082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G036082E0AtanMagnitude q11EdgeS005G036082E0AtanReduced q11EdgeS005G036082E0AtanShifted q11EdgeS005G036082E0AtanPositive
    q11EdgeS005G036082E0AtanReduced_exact q11EdgeS005G036082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082E0AtanMagnitude = N3.frac (89238703287522527088071) (132961966958450000000000) := by simp only [q11EdgeS005G036082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (132961966958450000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (89238703287522527088071 : Int) * 1 ≤ (1 : Int) * 132961966958450000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G036082E0AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G036082E0AtanShifted.lo = N3.frac (60950074494380403515498858475971447670240148923988363788703758167619928291570559934276471554571050099703888124558962693820660134204305077102990731264219472388706814250986763) (((30040740966796875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5488251129088e9b
  have hBridge10 : q11EdgeS005G036082E0AtanShifted.hi = N3.frac (60950074494474183515140901878654186160972303353183829891642541825939111762720380939810404519169553128098510294090358136654479388799692047463330757788200398403652837186458357) (((30040740966796875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_83708bd06e2ae8c0
  have hBridge11 : q11EdgeS005G036082E0AtanPositive.lo = N3.frac (60950074494380403515498858475971447670240148923988363788703758167619928291570559934276471554571050099703888124558962693820660134204305077102990731264219472388706814250986763) (((30040740966796875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e0a0596d2586b5a5
  have hBridge12 : q11EdgeS005G036082E0AtanPositive.hi = N3.frac (60950074494474183515140901878654186160972303353183829891642541825939111762720380939810404519169553128098510294090358136654479388799692047463330757788200398403652837186458357) (((30040740966796875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f00eda7f240f652e
  have hInt13 : (((30040740966796875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 30040740966796875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 30040740966796874)
  have hInt14 : (((30040740966796875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 30040740966796875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 30040740966796874)
  have hInt15 : (60950074494380403515498858475971447670240148923988363788703758167619928291570559934276471554571050099703888124558962693820660134204305077102990731264219472388706814250986763 : Int) * ((30040740966796875 * 2 ^ 520 : Nat) : Int) = (60950074494380403515498858475971447670240148923988363788703758167619928291570559934276471554571050099703888124558962693820660134204305077102990731264219472388706814250986763 : Int) * ((30040740966796875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G036082E0AtanShifted.lo = q11EdgeS005G036082E0AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((30040740966796875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 30040740966796875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 30040740966796874)
  have hInt18 : (((30040740966796875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 30040740966796875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 30040740966796874)
  have hInt19 : (60950074494474183515140901878654186160972303353183829891642541825939111762720380939810404519169553128098510294090358136654479388799692047463330757788200398403652837186458357 : Int) * ((30040740966796875 * 2 ^ 520 : Nat) : Int) = (60950074494474183515140901878654186160972303353183829891642541825939111762720380939810404519169553128098510294090358136654479388799692047463330757788200398403652837186458357 : Int) * ((30040740966796875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G036082E0AtanShifted.hi = q11EdgeS005G036082E0AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G036082E0AtanValue_exact : atanI q11EdgeS005G036082E0AtanArgument = q11EdgeS005G036082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G036082E0AtanArgument q11EdgeS005G036082E0AtanMagnitude q11EdgeS005G036082E0AtanPositive q11EdgeS005G036082E0AtanValue
    q11EdgeS005G036082E0AtanMagnitude_exact q11EdgeS005G036082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082E0AtanArgument = N3.frac (-89238703287522527088071) (132961966958450000000000) := by simp only [q11EdgeS005G036082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (132961966958450000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-89238703287522527088071 : Int) * 1 < (0 : Int) * 132961966958450000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G036082E0AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G036082E0AtanPositive.lo = N3.frac (60950074494380403515498858475971447670240148923988363788703758167619928291570559934276471554571050099703888124558962693820660134204305077102990731264219472388706814250986763) (((30040740966796875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e0a0596d2586b5a5
  have hBridge10 : q11EdgeS005G036082E0AtanPositive.hi = N3.frac (60950074494474183515140901878654186160972303353183829891642541825939111762720380939810404519169553128098510294090358136654479388799692047463330757788200398403652837186458357) (((30040740966796875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f00eda7f240f652e
  have hBridge11 : (-q11EdgeS005G036082E0AtanPositive.hi) = N3.frac (-60950074494474183515140901878654186160972303353183829891642541825939111762720380939810404519169553128098510294090358136654479388799692047463330757788200398403652837186458357) (((30040740966796875 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (60950074494474183515140901878654186160972303353183829891642541825939111762720380939810404519169553128098510294090358136654479388799692047463330757788200398403652837186458357) (((30040740966796875 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((30040740966796875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 30040740966796875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 30040740966796874)
  have hInt13 : (-649928649526 : Int) * ((30040740966796875 * 2 ^ 520 : Nat) : Int) ≤ (-60950074494474183515140901878654186160972303353183829891642541825939111762720380939810404519169553128098510294090358136654479388799692047463330757788200398403652837186458357 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 84728011825244820609034174471087619859320399688630094192759767139298659876052786103385135791423643361177430696756032862871288298335563347863232774134901080716467870491475968 rfl
  have hInt14 : (-60950074494474183515140901878654186160972303353183829891642541825939111762720380939810404519169553128098510294090358136654479388799692047463330757788200398403652837186458357 : Int) * 1099511627776 < ((-649928649526 : Int)+1) * ((30040740966796875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 18383792323483648296381300978981753435503824761726446675963910955729554710694462375437872116842337589075499853262109373919055282859826533316615844930442919283532129508524031 rfl
  have hBridge15 : (rdn (-q11EdgeS005G036082E0AtanPositive.hi)) = N3.frac (-649928649526) 1099511627776 := root129_rdn_cert (-649928649526 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G036082E0AtanPositive.lo) = N3.frac (-60950074494380403515498858475971447670240148923988363788703758167619928291570559934276471554571050099703888124558962693820660134204305077102990731264219472388706814250986763) (((30040740966796875 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (60950074494380403515498858475971447670240148923988363788703758167619928291570559934276471554571050099703888124558962693820660134204305077102990731264219472388706814250986763) (((30040740966796875 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((30040740966796875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 30040740966796875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 30040740966796874)
  have hInt18 : ((-649928649524 : Int)-1) * ((30040740966796875 * 2 ^ 520 : Nat) : Int) < (-60950074494380403515498858475971447670240148923988363788703758167619928291570559934276471554571050099703888124558962693820660134204305077102990731264219472388706814250986763 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 84728407735772190714158342263258853032611248159526750764069711575404073454957275533527574926194232116885734633698853509225840758658701302912667217338683663274269999640870911 rfl
  have hInt19 : (-60950074494380403515498858475971447670240148923988363788703758167619928291570559934276471554571050099703888124558962693820660134204305077102990731264219472388706814250986763 : Int) * 1099511627776 ≤ (-649928649524 : Int) * ((30040740966796875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 18383396412956278191257133186810520262212976290829790104653966519624141131789972945295432982071748833367195916319288727564502822536688578267181401726660336725730000359129088 rfl
  have hBridge20 : (rup (-q11EdgeS005G036082E0AtanPositive.lo)) = N3.frac (-649928649524) 1099511627776 := root129_rup_cert (-649928649524 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G036082E0AtanValue.lo = N3.frac (-324964324763) (549755813888) := by simp only [q11EdgeS005G036082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G036082E0AtanValue.hi = N3.frac (-162482162381) (274877906944) := by simp only [q11EdgeS005G036082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-649928649526 : Int) * 549755813888 = (-324964324763 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G036082E0AtanPositive.hi)) = q11EdgeS005G036082E0AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-649928649524 : Int) * 274877906944 = (-162482162381 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G036082E0AtanPositive.lo)) = q11EdgeS005G036082E0AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G036082E0 : EV := ⟨⟨((56490541093 : Rat) / 274877906944), ((112981082187 : Rat) / 549755813888)⟩, ⟨((-3177525385517 : Rat) / 2199023255552), ((-3177525385515 : Rat) / 2199023255552)⟩, ⟨((-324964324763 : Rat) / 549755813888), ((-162482162381 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS005G036082E0AtU_exact : edge q11EdgeS005G036082E0U q11EdgeS005G036082Y = q11EdgeS005G036082E0 := by
  refine q11Edge082_exact q11EdgeS005G036082E0U q11EdgeS005G036082Y q11EdgeS005G036082E0LogArgument q11EdgeS005G036082E0AtanArgument q11EdgeS005G036082E0LogValue q11EdgeS005G036082E0AtanValue q11EdgeS005G036082E0
    q11EdgeS005G036082E0LogArgument_exact q11EdgeS005G036082E0AtanArgument_exact q11EdgeS005G036082E0LogValue_exact q11EdgeS005G036082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082E0U = N3.frac (-89238703287522527088071) (679239036534770486605000) := by simp only [q11EdgeS005G036082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (679239036534770486605000 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-89238703287522527088071 : Int) * 1 < (0 : Int) * 679239036534770486605000 := by decide +kernel
  have hBridge19 : q11EdgeS005G036082E0U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (135847807306954097321 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 135847807306954097321 ≤ (26592393391690000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G036082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G036082E0LogValue.lo = N3.frac (-3177525385517) (1099511627776) := by simp only [q11EdgeS005G036082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G036082E0LogValue.hi = N3.frac (-3177525385515) (1099511627776) := by simp only [q11EdgeS005G036082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-3177525385517 : Int) * (2199023255552 : Int) = (-3177525385517 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082E0LogValue.lo) = N3.frac (-3177525385517) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-3177525385515 : Int) * (2199023255552 : Int) = (-3177525385515 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082E0LogValue.hi) = N3.frac (-3177525385515) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G036082E0AtanValue.lo = N3.frac (-324964324763) (549755813888) := by simp only [q11EdgeS005G036082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G036082E0AtanValue.hi = N3.frac (-162482162381) (274877906944) := by simp only [q11EdgeS005G036082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-3177525385515 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-5376548641067 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082E0LogValue.hi) - (1 : Rat)) = N3.frac (-5376548641067) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1493662437418694864299254307880960000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-89238703287522527088071 : Int) * (-5376548641067 : Int) * (1493662437418694864299254307880960000 : Int) = (479796228891110468392517831676411757 : Int) * 679239036534770486605000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G036082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082E0LogValue.hi) - (1 : Rat))) = N3.frac (479796228891110468392517831676411757) (1493662437418694864299254307880960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (583461889616677681366896214016 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (26592393391690000000 : Int) * (-324964324763 : Int) * (583461889616677681366896214016 : Int) = (-67512337205957845511089609375 : Int) * 135847807306954097321 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G036082Y * q11EdgeS005G036082E0AtanValue.lo) = N3.frac (-67512337205957845511089609375) (583461889616677681366896214016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1493662437418694864299254307880960000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (583461889616677681366896214016 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (1493662437418694864299254307880960000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((479796228891110468392517831676411757 : Int) * 583461889616677681366896214016 + (-67512337205957845511089609375 : Int) * 1493662437418694864299254307880960000) * (1493662437418694864299254307880960000 : Int) = (306964645643858383884128431676411757 : Int) * 1493662437418694864299254307880960000 * 583461889616677681366896214016 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G036082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G036082Y * q11EdgeS005G036082E0AtanValue.lo)) = N3.frac (306964645643858383884128431676411757) (1493662437418694864299254307880960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-3177525385517 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-5376548641069 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082E0LogValue.lo) - (1 : Rat)) = N3.frac (-5376548641069) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (1493662437418694864299254307880960000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-89238703287522527088071 : Int) * (-5376548641069 : Int) * (1493662437418694864299254307880960000 : Int) = (479796228891288945799092876730587899 : Int) * 679239036534770486605000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G036082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082E0LogValue.lo) - (1 : Rat))) = N3.frac (479796228891288945799092876730587899) (1493662437418694864299254307880960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (291730944808338840683448107008 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (26592393391690000000 : Int) * (-162482162381 : Int) * (291730944808338840683448107008 : Int) = (-33756168602875046218858515625 : Int) * 135847807306954097321 * 274877906944 := by decide +kernel
  have hBridge72 : (q11EdgeS005G036082Y * q11EdgeS005G036082E0AtanValue.hi) = N3.frac (-33756168602875046218858515625) (291730944808338840683448107008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1493662437418694864299254307880960000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (291730944808338840683448107008 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1493662437418694864299254307880960000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((479796228891288945799092876730587899 : Int) * 291730944808338840683448107008 + (-33756168602875046218858515625 : Int) * 1493662437418694864299254307880960000) * (1493662437418694864299254307880960000 : Int) = (306964645644568709158537276730587899 : Int) * 1493662437418694864299254307880960000 * 291730944808338840683448107008 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G036082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G036082Y * q11EdgeS005G036082E0AtanValue.hi)) = N3.frac (306964645644568709158537276730587899) (1493662437418694864299254307880960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1493662437418694864299254307880960000 : Nat) := by decide +kernel
  have hInt79 : (225962164372 : Int) * 1493662437418694864299254307880960000 ≤ (306964645643858383884128431676411757 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (306964645643858383884128431676411757 : Int) * 1099511627776 < ((225962164372 : Int)+1) * 1493662437418694864299254307880960000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G036082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G036082Y * q11EdgeS005G036082E0AtanValue.lo))) = N3.frac (225962164372) 1099511627776 := root129_rdn_cert (225962164372 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1493662437418694864299254307880960000 : Nat) := by decide +kernel
  have hInt83 : ((225962164374 : Int)-1) * 1493662437418694864299254307880960000 < (306964645644568709158537276730587899 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (306964645644568709158537276730587899 : Int) * 1099511627776 ≤ (225962164374 : Int) * 1493662437418694864299254307880960000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G036082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G036082Y * q11EdgeS005G036082E0AtanValue.hi))) = N3.frac (225962164374) 1099511627776 := root129_rup_cert (225962164374 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G036082E0.g.lo = N3.frac (56490541093) (274877906944) := by simp only [q11EdgeS005G036082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (225962164372 : Int) * 274877906944 = (56490541093 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G036082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G036082Y * q11EdgeS005G036082E0AtanValue.lo))) = q11EdgeS005G036082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G036082E0.g.hi = N3.frac (112981082187) (549755813888) := by simp only [q11EdgeS005G036082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (225962164374 : Int) * 549755813888 = (112981082187 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G036082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G036082Y * q11EdgeS005G036082E0AtanValue.hi))) = q11EdgeS005G036082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G036082E0.l.lo = N3.frac (-3177525385517) (2199023255552) := by simp only [q11EdgeS005G036082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-3177525385517 : Int) * 2199023255552 = (-3177525385517 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082E0LogValue.lo) = q11EdgeS005G036082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G036082E0.l.hi = N3.frac (-3177525385515) (2199023255552) := by simp only [q11EdgeS005G036082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-3177525385515 : Int) * 2199023255552 = (-3177525385515 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082E0LogValue.hi) = q11EdgeS005G036082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G036082E0.a.lo = N3.frac (-324964324763) (549755813888) := by simp only [q11EdgeS005G036082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-324964324763 : Int) * 549755813888 = (-324964324763 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G036082E0AtanValue.lo = q11EdgeS005G036082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G036082E0.a.hi = N3.frac (-162482162381) (274877906944) := by simp only [q11EdgeS005G036082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-162482162381 : Int) * 274877906944 = (-162482162381 : Int) * 274877906944 := by decide +kernel
  have hBridge115 : q11EdgeS005G036082E0AtanValue.hi = q11EdgeS005G036082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G036082E0_exact : edge (q11EdgeS005G036082X) q11EdgeS005G036082Y = q11EdgeS005G036082E0 := by
  rw [q11EdgeS005G036082E0U_exact]
  exact q11EdgeS005G036082E0AtU_exact

end Li2Lean.P0.Q11Data
end
