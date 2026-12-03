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

def q11EdgeS005G036082E2U : Rat := ((-1447716776357063500298071 : Rat) / 679239036534770486605000)
def q11EdgeS005G036082E2LogArgument : Rat := ((2113562749203147764629117520023302549105846321041 : Rat) / 461365668752683275891641698903748484426025000000)
def q11EdgeS005G036082E2AtanArgument : Rat := ((-1447716776357063500298071 : Rat) / 132961966958450000000000)
theorem q11EdgeS005G036082E2U_exact : q11EdgeS005G036082X - 2 = q11EdgeS005G036082E2U := by
  have hBridge1 : q11EdgeS005G036082X = N3.frac (-89238703287522527088071) (679239036534770486605000) := by simp only [q11EdgeS005G036082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-89238703287522527088071 : Int) * 1 - (2 : Int) * 679239036534770486605000) * (679239036534770486605000 : Int) = (-1447716776357063500298071 : Int) * 679239036534770486605000 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G036082X - (2 : Rat)) = N3.frac (-1447716776357063500298071) (679239036534770486605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G036082E2U = N3.frac (-1447716776357063500298071) (679239036534770486605000) := by simp only [q11EdgeS005G036082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-1447716776357063500298071 : Int) * 679239036534770486605000 = (-1447716776357063500298071 : Int) * 679239036534770486605000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G036082X - (2 : Rat)) = q11EdgeS005G036082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G036082E2LogArgument_exact : q11EdgeS005G036082E2U ^ 2 + q11EdgeS005G036082Y ^ 2 = q11EdgeS005G036082E2LogArgument := by
  have hBridge1 : q11EdgeS005G036082E2U = N3.frac (-1447716776357063500298071) (679239036534770486605000) := by simp only [q11EdgeS005G036082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (461365668752683275891641698903748484426025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-1447716776357063500298071 : Int) * (-1447716776357063500298071 : Int) * (461365668752683275891641698903748484426025000000 : Int) = (2095883864545687815085091117523302549105846321041 : Int) * 679239036534770486605000 * 679239036534770486605000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082E2U * q11EdgeS005G036082E2U) = N3.frac (2095883864545687815085091117523302549105846321041) (461365668752683275891641698903748484426025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082E2U ^ 2) = (q11EdgeS005G036082E2U * q11EdgeS005G036082E2U) := pow_two q11EdgeS005G036082E2U
  have hBridge8 : (q11EdgeS005G036082E2U ^ 2) = N3.frac (2095883864545687815085091117523302549105846321041) (461365668752683275891641698903748484426025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((2095883864545687815085091117523302549105846321041 : Int) * 18454626750107331035665667956149939377041 + (707155386298397981761056100000000000000 : Int) * 461365668752683275891641698903748484426025000000) * (461365668752683275891641698903748484426025000000 : Int) = (2113562749203147764629117520023302549105846321041 : Int) * 461365668752683275891641698903748484426025000000 * 18454626750107331035665667956149939377041 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G036082E2U ^ 2) + (q11EdgeS005G036082Y ^ 2)) = N3.frac (2113562749203147764629117520023302549105846321041) (461365668752683275891641698903748484426025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G036082E2LogArgument = N3.frac (2113562749203147764629117520023302549105846321041) (461365668752683275891641698903748484426025000000) := by simp only [q11EdgeS005G036082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (461365668752683275891641698903748484426025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (461365668752683275891641698903748484426025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2113562749203147764629117520023302549105846321041 : Int) * 461365668752683275891641698903748484426025000000 = (2113562749203147764629117520023302549105846321041 : Int) * 461365668752683275891641698903748484426025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G036082E2U ^ 2) + (q11EdgeS005G036082Y ^ 2)) = q11EdgeS005G036082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G036082E2AtanArgument_exact : q11EdgeS005G036082E2U / q11EdgeS005G036082Y = q11EdgeS005G036082E2AtanArgument := by
  have hBridge1 : q11EdgeS005G036082E2U = N3.frac (-1447716776357063500298071) (679239036534770486605000) := by simp only [q11EdgeS005G036082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082Y = N3.frac (26592393391690000000) (135847807306954097321) := by simp only [q11EdgeS005G036082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (132961966958450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (26592393391690000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-1447716776357063500298071 : Int) * 135847807306954097321 * (132961966958450000000000 : Int) = (-1447716776357063500298071 : Int) * 679239036534770486605000 * (26592393391690000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082E2U / q11EdgeS005G036082Y) = N3.frac (-1447716776357063500298071) (132961966958450000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G036082E2AtanArgument = N3.frac (-1447716776357063500298071) (132961966958450000000000) := by simp only [q11EdgeS005G036082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (132961966958450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (132961966958450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-1447716776357063500298071 : Int) * 132961966958450000000000 = (-1447716776357063500298071 : Int) * 132961966958450000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G036082E2U / q11EdgeS005G036082Y) = q11EdgeS005G036082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G036082E2LogK : Int := 2
def q11EdgeS005G036082E2LogDown : Rat := ((157405433489 : Rat) / 137438953472)
def q11EdgeS005G036082E2LogUp : Rat := ((1259243467913 : Rat) / 1099511627776)
def q11EdgeS005G036082E2LogY : Rat := ((19966480017 : Rat) / 294844386961)
theorem q11EdgeS005G036082E2LogK_exact : logRed q11EdgeS005G036082E2LogArgument = q11EdgeS005G036082E2LogK := by
  have hBridge1 : q11EdgeS005G036082E2LogArgument = N3.frac (2113562749203147764629117520023302549105846321041) (461365668752683275891641698903748484426025000000) := by simp only [q11EdgeS005G036082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (461365668752683275891641698903748484426025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (88140612731886444655489605447397241912446656561 : Int) * 2113562749203147764629117520023302549105846321041 + (-403781053466112342597552947561975092268502881627 : Int) * 461365668752683275891641698903748484426025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G036082E2LogArgument.num = (2113562749203147764629117520023302549105846321041 : Int) ∧ q11EdgeS005G036082E2LogArgument.den = (461365668752683275891641698903748484426025000000 : Nat) := N3.canonical hInt2 (88140612731886444655489605447397241912446656561) (-403781053466112342597552947561975092268502881627) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 160 ≤ 2113562749203147764629117520023302549105846321041 := by decide +kernel
  have hInt6 : (2113562749203147764629117520023302549105846321041 : Nat) < 2 ^ (160 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 2113562749203147764629117520023302549105846321041 = 160 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 158 ≤ 461365668752683275891641698903748484426025000000 := by decide +kernel
  have hInt9 : (461365668752683275891641698903748484426025000000 : Nat) < 2 ^ (158 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 461365668752683275891641698903748484426025000000 = 158 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (461365668752683275891641698903748484426025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1845462675010733103566566795614993937704100000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2113562749203147764629117520023302549105846321041 : Int) * 1 * (1845462675010733103566566795614993937704100000000 : Int) = (2113562749203147764629117520023302549105846321041 : Int) * 461365668752683275891641698903748484426025000000 * (4 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G036082E2LogArgument / pow2z (2 : Int)) = N3.frac (2113562749203147764629117520023302549105846321041) (1845462675010733103566566795614993937704100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1845462675010733103566566795614993937704100000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (2113562749203147764629117520023302549105846321041 : Int) * 3 ≤ (4 : Int) * 1845462675010733103566566795614993937704100000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G036082E2LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (1845462675010733103566566795614993937704100000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 1845462675010733103566566795614993937704100000000 ≤ (2113562749203147764629117520023302549105846321041 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G036082E2LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (160 : Int) - 158 = 2 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G036082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G036082E2LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2113562749203147764629117520023302549105846321041 : Int) - (Nat.log2 461365668752683275891641698903748484426025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G036082E2LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS005G036082E2LogDown_exact : rdn (q11EdgeS005G036082E2LogArgument / pow2z q11EdgeS005G036082E2LogK) = q11EdgeS005G036082E2LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G036082E2LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G036082E2LogK]
  have hBridge8 : pow2z q11EdgeS005G036082E2LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082E2LogArgument = N3.frac (2113562749203147764629117520023302549105846321041) (461365668752683275891641698903748484426025000000) := by simp only [q11EdgeS005G036082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (461365668752683275891641698903748484426025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1845462675010733103566566795614993937704100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2113562749203147764629117520023302549105846321041 : Int) * 1 * (1845462675010733103566566795614993937704100000000 : Int) = (2113562749203147764629117520023302549105846321041 : Int) * 461365668752683275891641698903748484426025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082E2LogArgument / pow2z q11EdgeS005G036082E2LogK) = N3.frac (2113562749203147764629117520023302549105846321041) (1845462675010733103566566795614993937704100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1845462675010733103566566795614993937704100000000 : Nat) := by decide +kernel
  have hInt17 : (1259243467912 : Int) * 1845462675010733103566566795614993937704100000000 ≤ (2113562749203147764629117520023302549105846321041 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (2113562749203147764629117520023302549105846321041 : Int) * 1099511627776 < ((1259243467912 : Int)+1) * 1845462675010733103566566795614993937704100000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G036082E2LogArgument / pow2z q11EdgeS005G036082E2LogK)) = N3.frac (1259243467912) 1099511627776 := root129_rdn_cert (1259243467912 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G036082E2LogDown = N3.frac (157405433489) (137438953472) := by simp only [q11EdgeS005G036082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1259243467912 : Int) * 137438953472 = (157405433489 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G036082E2LogArgument / pow2z q11EdgeS005G036082E2LogK)) = q11EdgeS005G036082E2LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G036082E2LogUp_exact : rup (q11EdgeS005G036082E2LogArgument / pow2z q11EdgeS005G036082E2LogK) = q11EdgeS005G036082E2LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G036082E2LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G036082E2LogK]
  have hBridge8 : pow2z q11EdgeS005G036082E2LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082E2LogArgument = N3.frac (2113562749203147764629117520023302549105846321041) (461365668752683275891641698903748484426025000000) := by simp only [q11EdgeS005G036082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (461365668752683275891641698903748484426025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1845462675010733103566566795614993937704100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2113562749203147764629117520023302549105846321041 : Int) * 1 * (1845462675010733103566566795614993937704100000000 : Int) = (2113562749203147764629117520023302549105846321041 : Int) * 461365668752683275891641698903748484426025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082E2LogArgument / pow2z q11EdgeS005G036082E2LogK) = N3.frac (2113562749203147764629117520023302549105846321041) (1845462675010733103566566795614993937704100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1845462675010733103566566795614993937704100000000 : Nat) := by decide +kernel
  have hInt17 : ((1259243467913 : Int)-1) * 1845462675010733103566566795614993937704100000000 < (2113562749203147764629117520023302549105846321041 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (2113562749203147764629117520023302549105846321041 : Int) * 1099511627776 ≤ (1259243467913 : Int) * 1845462675010733103566566795614993937704100000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G036082E2LogArgument / pow2z q11EdgeS005G036082E2LogK)) = N3.frac (1259243467913) 1099511627776 := root129_rup_cert (1259243467913 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G036082E2LogUp = N3.frac (1259243467913) (1099511627776) := by simp only [q11EdgeS005G036082E2LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1259243467913 : Int) * 1099511627776 = (1259243467913 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G036082E2LogArgument / pow2z q11EdgeS005G036082E2LogK)) = q11EdgeS005G036082E2LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G036082E2LogY_exact : logCoordinate q11EdgeS005G036082E2LogDown = q11EdgeS005G036082E2LogY := by
  have hBridge1 : q11EdgeS005G036082E2LogDown = N3.frac (157405433489) (137438953472) := by simp only [q11EdgeS005G036082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((157405433489 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (19966480017 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G036082E2LogDown - (1 : Rat)) = N3.frac (19966480017) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((157405433489 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (294844386961 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G036082E2LogDown + (1 : Rat)) = N3.frac (294844386961) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (294844386961 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (294844386961 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (19966480017 : Int) * 137438953472 * (294844386961 : Int) = (19966480017 : Int) * 137438953472 * (294844386961 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G036082E2LogDown - (1 : Rat)) / (q11EdgeS005G036082E2LogDown + (1 : Rat))) = N3.frac (19966480017) (294844386961) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G036082E2LogDown = ((q11EdgeS005G036082E2LogDown - (1 : Rat)) / (q11EdgeS005G036082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G036082E2LogDown = N3.frac (19966480017) (294844386961) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G036082E2LogY = N3.frac (19966480017) (294844386961) := by simp only [q11EdgeS005G036082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (294844386961 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (294844386961 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (19966480017 : Int) * 294844386961 = (19966480017 : Int) * 294844386961 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G036082E2LogDown = q11EdgeS005G036082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G036082E2LogH0 : Rat := ((174045130598790052413382978667790060566040699539858420882988182413993229457881871548230755693412784271995400732605732 : Rat) / 173778757749912361946407186266203837205117777234970438840882946816614317014858728468331494594913933731267300650156035)
def q11EdgeS005G036082E2LogH1 : Rat := ((2004509849576444022575892644511585964841332090522787902405173834359061397289152192718055132419 : Rat) / 5996974667367289990782467397076547874734167657638384332236250903718845567705089355160383030505)
def q11EdgeS005G036082E2LogH2 : Rat := ((4614031420911462667553589519431893662592436417061579702604382946571552 : Rat) / 22994566722975255920773043737908414037581192251466843734371004468301635)
def q11EdgeS005G036082E2LogH3 : Rat := ((7584439883313063197135748043800067622366107205 : Rat) / 52901684076262972301749195491946507381885510087)
def q11EdgeS005G036082E2LogH4 : Rat := ((87259389151355483441212 : Rat) / 782398912701671161339689)
def q11EdgeS005G036082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G036082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G036082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G036082E2LogP1 : Rat := ((398660324269260320289 : Rat) / 86933212522407906815521)
def q11EdgeS005G036082E2LogP2 : Rat := ((158930054146471789126014147354134865043521 : Rat) / 7557383439466138900249885070278072483126501441)
def q11EdgeS005G036082E2LogP3 : Rat := ((63359106922163544192863583272156584736465951630924254384297569 : Rat) / 656987620656435883450658392511668972502319778613338392410600127665761)
def q11EdgeS005G036082E2LogP4 : Rat := ((25258762111000454732002067497288778669718075554053782466388336022566831921224077441 : Rat) / 57114044451117047531261594257871884521277787215603660307011913368750910168619898620575076481)
def q11EdgeS005G036082E2LogP5 : Rat := ((10069666293811547623718917608502535978564270172769480800493115747809020259858834684246975192702199500449 : Rat) / 4965107364283210341325919607605823920146222206713441109739512766188980486138820813380899845568969535179065732861601)
def q11EdgeS005G036082E2LogP6 : Rat := ((4014376429974152342088258670504258756609883749156778618327804650296058762312493774657216663349264011528068218361673539309761 : Rat) / 431632733695804897932598958540180809786898037937935685243935520514300349566299257833501164489564446491876755725733595231763231746531709121)
theorem q11EdgeS005G036082E2LogH6_exact : hsum (q11EdgeS005G036082E2LogY ^ 2) 6 0 = q11EdgeS005G036082E2LogH6 := by
  have hBridge1 : q11EdgeS005G036082E2LogY = N3.frac (19966480017) (294844386961) := by simp only [q11EdgeS005G036082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (294844386961 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (294844386961 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (86933212522407906815521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (19966480017 : Int) * (19966480017 : Int) * (86933212522407906815521 : Int) = (398660324269260320289 : Int) * 294844386961 * 294844386961 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082E2LogY * q11EdgeS005G036082E2LogY) = N3.frac (398660324269260320289) (86933212522407906815521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082E2LogY ^ 2) = (q11EdgeS005G036082E2LogY * q11EdgeS005G036082E2LogY) := pow_two q11EdgeS005G036082E2LogY
  have hBridge8 : (q11EdgeS005G036082E2LogY ^ 2) = N3.frac (398660324269260320289) (86933212522407906815521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082E2LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G036082E2LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G036082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G036082E2LogH5_exact : hsum (q11EdgeS005G036082E2LogY ^ 2) 5 1 = q11EdgeS005G036082E2LogH5 := by
  have hBridge1 : q11EdgeS005G036082E2LogY = N3.frac (19966480017) (294844386961) := by simp only [q11EdgeS005G036082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (294844386961 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (294844386961 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (86933212522407906815521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (19966480017 : Int) * (19966480017 : Int) * (86933212522407906815521 : Int) = (398660324269260320289 : Int) * 294844386961 * 294844386961 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082E2LogY * q11EdgeS005G036082E2LogY) = N3.frac (398660324269260320289) (86933212522407906815521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082E2LogY ^ 2) = (q11EdgeS005G036082E2LogY * q11EdgeS005G036082E2LogY) := pow_two q11EdgeS005G036082E2LogY
  have hBridge8 : (q11EdgeS005G036082E2LogY ^ 2) = N3.frac (398660324269260320289) (86933212522407906815521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082E2LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G036082E2LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G036082E2LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G036082E2LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (86933212522407906815521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (398660324269260320289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 86933212522407906815521 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G036082E2LogY ^ 2) * q11EdgeS005G036082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G036082E2LogY ^ 2) * q11EdgeS005G036082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G036082E2LogY ^ 2) * q11EdgeS005G036082E2LogH6)) = q11EdgeS005G036082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G036082E2LogY ^ 2) 5 0 q11EdgeS005G036082E2LogH6 q11EdgeS005G036082E2LogH5 q11EdgeS005G036082E2LogH6_exact hBridge32
theorem q11EdgeS005G036082E2LogH4_exact : hsum (q11EdgeS005G036082E2LogY ^ 2) 4 2 = q11EdgeS005G036082E2LogH4 := by
  have hBridge1 : q11EdgeS005G036082E2LogY = N3.frac (19966480017) (294844386961) := by simp only [q11EdgeS005G036082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (294844386961 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (294844386961 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (86933212522407906815521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (19966480017 : Int) * (19966480017 : Int) * (86933212522407906815521 : Int) = (398660324269260320289 : Int) * 294844386961 * 294844386961 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082E2LogY * q11EdgeS005G036082E2LogY) = N3.frac (398660324269260320289) (86933212522407906815521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082E2LogY ^ 2) = (q11EdgeS005G036082E2LogY * q11EdgeS005G036082E2LogY) := pow_two q11EdgeS005G036082E2LogY
  have hBridge8 : (q11EdgeS005G036082E2LogY ^ 2) = N3.frac (398660324269260320289) (86933212522407906815521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082E2LogH4 = N3.frac (87259389151355483441212) (782398912701671161339689) := by simp only [q11EdgeS005G036082E2LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G036082E2LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G036082E2LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (86933212522407906815521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (86933212522407906815521 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (398660324269260320289 : Int) * (1 : Int) * (86933212522407906815521 : Int) = (36241847660841847299 : Int) * 86933212522407906815521 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G036082E2LogY ^ 2) * q11EdgeS005G036082E2LogH5) = N3.frac (36241847660841847299) (86933212522407906815521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (86933212522407906815521 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (782398912701671161339689 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 86933212522407906815521 + (36241847660841847299 : Int) * 9) * (782398912701671161339689 : Int) = (87259389151355483441212 : Int) * 9 * 86933212522407906815521 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G036082E2LogY ^ 2) * q11EdgeS005G036082E2LogH5)) = N3.frac (87259389151355483441212) (782398912701671161339689) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (782398912701671161339689 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (782398912701671161339689 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (87259389151355483441212 : Int) * 782398912701671161339689 = (87259389151355483441212 : Int) * 782398912701671161339689 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G036082E2LogY ^ 2) * q11EdgeS005G036082E2LogH5)) = q11EdgeS005G036082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G036082E2LogY ^ 2) 4 1 q11EdgeS005G036082E2LogH5 q11EdgeS005G036082E2LogH4 q11EdgeS005G036082E2LogH5_exact hBridge32
theorem q11EdgeS005G036082E2LogH3_exact : hsum (q11EdgeS005G036082E2LogY ^ 2) 3 3 = q11EdgeS005G036082E2LogH3 := by
  have hBridge1 : q11EdgeS005G036082E2LogY = N3.frac (19966480017) (294844386961) := by simp only [q11EdgeS005G036082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (294844386961 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (294844386961 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (86933212522407906815521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (19966480017 : Int) * (19966480017 : Int) * (86933212522407906815521 : Int) = (398660324269260320289 : Int) * 294844386961 * 294844386961 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082E2LogY * q11EdgeS005G036082E2LogY) = N3.frac (398660324269260320289) (86933212522407906815521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082E2LogY ^ 2) = (q11EdgeS005G036082E2LogY * q11EdgeS005G036082E2LogY) := pow_two q11EdgeS005G036082E2LogY
  have hBridge8 : (q11EdgeS005G036082E2LogY ^ 2) = N3.frac (398660324269260320289) (86933212522407906815521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082E2LogH3 = N3.frac (7584439883313063197135748043800067622366107205) (52901684076262972301749195491946507381885510087) := by simp only [q11EdgeS005G036082E2LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G036082E2LogH4 = N3.frac (87259389151355483441212) (782398912701671161339689) := by simp only [q11EdgeS005G036082E2LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (86933212522407906815521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (782398912701671161339689 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7557383439466138900249885070278072483126501441 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (398660324269260320289 : Int) * (87259389151355483441212 : Int) * (7557383439466138900249885070278072483126501441 : Int) = (3865206263846328126551853360285019891372252 : Int) * 86933212522407906815521 * 782398912701671161339689 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G036082E2LogY ^ 2) * q11EdgeS005G036082E2LogH4) = N3.frac (3865206263846328126551853360285019891372252) (7557383439466138900249885070278072483126501441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (7557383439466138900249885070278072483126501441 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (52901684076262972301749195491946507381885510087 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 7557383439466138900249885070278072483126501441 + (3865206263846328126551853360285019891372252 : Int) * 7) * (52901684076262972301749195491946507381885510087 : Int) = (7584439883313063197135748043800067622366107205 : Int) * 7 * 7557383439466138900249885070278072483126501441 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G036082E2LogY ^ 2) * q11EdgeS005G036082E2LogH4)) = N3.frac (7584439883313063197135748043800067622366107205) (52901684076262972301749195491946507381885510087) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (52901684076262972301749195491946507381885510087 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (52901684076262972301749195491946507381885510087 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (7584439883313063197135748043800067622366107205 : Int) * 52901684076262972301749195491946507381885510087 = (7584439883313063197135748043800067622366107205 : Int) * 52901684076262972301749195491946507381885510087 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G036082E2LogY ^ 2) * q11EdgeS005G036082E2LogH4)) = q11EdgeS005G036082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G036082E2LogY ^ 2) 3 2 q11EdgeS005G036082E2LogH4 q11EdgeS005G036082E2LogH3 q11EdgeS005G036082E2LogH4_exact hBridge32
theorem q11EdgeS005G036082E2LogH2_exact : hsum (q11EdgeS005G036082E2LogY ^ 2) 2 4 = q11EdgeS005G036082E2LogH2 := by
  have hBridge1 : q11EdgeS005G036082E2LogY = N3.frac (19966480017) (294844386961) := by simp only [q11EdgeS005G036082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (294844386961 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (294844386961 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (86933212522407906815521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (19966480017 : Int) * (19966480017 : Int) * (86933212522407906815521 : Int) = (398660324269260320289 : Int) * 294844386961 * 294844386961 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082E2LogY * q11EdgeS005G036082E2LogY) = N3.frac (398660324269260320289) (86933212522407906815521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082E2LogY ^ 2) = (q11EdgeS005G036082E2LogY * q11EdgeS005G036082E2LogY) := pow_two q11EdgeS005G036082E2LogY
  have hBridge8 : (q11EdgeS005G036082E2LogY ^ 2) = N3.frac (398660324269260320289) (86933212522407906815521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082E2LogH2 = N3.frac (4614031420911462667553589519431893662592436417061579702604382946571552) (22994566722975255920773043737908414037581192251466843734371004468301635) := by simp only [q11EdgeS005G036082E2LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G036082E2LogH3 = N3.frac (7584439883313063197135748043800067622366107205) (52901684076262972301749195491946507381885510087) := by simp only [q11EdgeS005G036082E2LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (86933212522407906815521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (52901684076262972301749195491946507381885510087 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4598913344595051184154608747581682807516238450293368746874200893660327 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (398660324269260320289 : Int) * (7584439883313063197135748043800067622366107205 : Int) * (4598913344595051184154608747581682807516238450293368746874200893660327 : Int) = (3023615263282296679796154370042171015239593353642191146036410582245 : Int) * 86933212522407906815521 * 52901684076262972301749195491946507381885510087 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G036082E2LogY ^ 2) * q11EdgeS005G036082E2LogH3) = N3.frac (3023615263282296679796154370042171015239593353642191146036410582245) (4598913344595051184154608747581682807516238450293368746874200893660327) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4598913344595051184154608747581682807516238450293368746874200893660327 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (22994566722975255920773043737908414037581192251466843734371004468301635 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4598913344595051184154608747581682807516238450293368746874200893660327 + (3023615263282296679796154370042171015239593353642191146036410582245 : Int) * 5) * (22994566722975255920773043737908414037581192251466843734371004468301635 : Int) = (4614031420911462667553589519431893662592436417061579702604382946571552 : Int) * 5 * 4598913344595051184154608747581682807516238450293368746874200893660327 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G036082E2LogY ^ 2) * q11EdgeS005G036082E2LogH3)) = N3.frac (4614031420911462667553589519431893662592436417061579702604382946571552) (22994566722975255920773043737908414037581192251466843734371004468301635) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22994566722975255920773043737908414037581192251466843734371004468301635 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (22994566722975255920773043737908414037581192251466843734371004468301635 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4614031420911462667553589519431893662592436417061579702604382946571552 : Int) * 22994566722975255920773043737908414037581192251466843734371004468301635 = (4614031420911462667553589519431893662592436417061579702604382946571552 : Int) * 22994566722975255920773043737908414037581192251466843734371004468301635 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G036082E2LogY ^ 2) * q11EdgeS005G036082E2LogH3)) = q11EdgeS005G036082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G036082E2LogY ^ 2) 2 3 q11EdgeS005G036082E2LogH3 q11EdgeS005G036082E2LogH2 q11EdgeS005G036082E2LogH3_exact hBridge32
theorem q11EdgeS005G036082E2LogH1_exact : hsum (q11EdgeS005G036082E2LogY ^ 2) 1 5 = q11EdgeS005G036082E2LogH1 := by
  have hBridge1 : q11EdgeS005G036082E2LogY = N3.frac (19966480017) (294844386961) := by simp only [q11EdgeS005G036082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (294844386961 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (294844386961 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (86933212522407906815521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (19966480017 : Int) * (19966480017 : Int) * (86933212522407906815521 : Int) = (398660324269260320289 : Int) * 294844386961 * 294844386961 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082E2LogY * q11EdgeS005G036082E2LogY) = N3.frac (398660324269260320289) (86933212522407906815521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082E2LogY ^ 2) = (q11EdgeS005G036082E2LogY * q11EdgeS005G036082E2LogY) := pow_two q11EdgeS005G036082E2LogY
  have hBridge8 : (q11EdgeS005G036082E2LogY ^ 2) = N3.frac (398660324269260320289) (86933212522407906815521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082E2LogH1 = N3.frac (2004509849576444022575892644511585964841332090522787902405173834359061397289152192718055132419) (5996974667367289990782467397076547874734167657638384332236250903718845567705089355160383030505) := by simp only [q11EdgeS005G036082E2LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G036082E2LogH2 = N3.frac (4614031420911462667553589519431893662592436417061579702604382946571552) (22994566722975255920773043737908414037581192251466843734371004468301635) := by simp only [q11EdgeS005G036082E2LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (86933212522407906815521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (22994566722975255920773043737908414037581192251466843734371004468301635 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1998991555789096663594155799025515958244722552546128110745416967906281855901696451720127676835 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (398660324269260320289 : Int) * (4614031420911462667553589519431893662592436417061579702604382946571552 : Int) * (1998991555789096663594155799025515958244722552546128110745416967906281855901696451720127676835 : Int) = (1839431262449119660578948495356668865536512658886597219918955484259847129151913665975818528 : Int) * 86933212522407906815521 * 22994566722975255920773043737908414037581192251466843734371004468301635 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G036082E2LogY ^ 2) * q11EdgeS005G036082E2LogH2) = N3.frac (1839431262449119660578948495356668865536512658886597219918955484259847129151913665975818528) (1998991555789096663594155799025515958244722552546128110745416967906281855901696451720127676835) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1998991555789096663594155799025515958244722552546128110745416967906281855901696451720127676835 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (5996974667367289990782467397076547874734167657638384332236250903718845567705089355160383030505 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1998991555789096663594155799025515958244722552546128110745416967906281855901696451720127676835 + (1839431262449119660578948495356668865536512658886597219918955484259847129151913665975818528 : Int) * 3) * (5996974667367289990782467397076547874734167657638384332236250903718845567705089355160383030505 : Int) = (2004509849576444022575892644511585964841332090522787902405173834359061397289152192718055132419 : Int) * 3 * 1998991555789096663594155799025515958244722552546128110745416967906281855901696451720127676835 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G036082E2LogY ^ 2) * q11EdgeS005G036082E2LogH2)) = N3.frac (2004509849576444022575892644511585964841332090522787902405173834359061397289152192718055132419) (5996974667367289990782467397076547874734167657638384332236250903718845567705089355160383030505) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5996974667367289990782467397076547874734167657638384332236250903718845567705089355160383030505 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5996974667367289990782467397076547874734167657638384332236250903718845567705089355160383030505 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2004509849576444022575892644511585964841332090522787902405173834359061397289152192718055132419 : Int) * 5996974667367289990782467397076547874734167657638384332236250903718845567705089355160383030505 = (2004509849576444022575892644511585964841332090522787902405173834359061397289152192718055132419 : Int) * 5996974667367289990782467397076547874734167657638384332236250903718845567705089355160383030505 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G036082E2LogY ^ 2) * q11EdgeS005G036082E2LogH2)) = q11EdgeS005G036082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G036082E2LogY ^ 2) 1 4 q11EdgeS005G036082E2LogH2 q11EdgeS005G036082E2LogH1 q11EdgeS005G036082E2LogH2_exact hBridge32
theorem q11EdgeS005G036082E2LogH0_exact : hsum (q11EdgeS005G036082E2LogY ^ 2) 0 6 = q11EdgeS005G036082E2LogH0 := by
  have hBridge1 : q11EdgeS005G036082E2LogY = N3.frac (19966480017) (294844386961) := by simp only [q11EdgeS005G036082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (294844386961 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (294844386961 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (86933212522407906815521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (19966480017 : Int) * (19966480017 : Int) * (86933212522407906815521 : Int) = (398660324269260320289 : Int) * 294844386961 * 294844386961 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082E2LogY * q11EdgeS005G036082E2LogY) = N3.frac (398660324269260320289) (86933212522407906815521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082E2LogY ^ 2) = (q11EdgeS005G036082E2LogY * q11EdgeS005G036082E2LogY) := pow_two q11EdgeS005G036082E2LogY
  have hBridge8 : (q11EdgeS005G036082E2LogY ^ 2) = N3.frac (398660324269260320289) (86933212522407906815521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082E2LogH0 = N3.frac (174045130598790052413382978667790060566040699539858420882988182413993229457881871548230755693412784271995400732605732) (173778757749912361946407186266203837205117777234970438840882946816614317014858728468331494594913933731267300650156035) := by simp only [q11EdgeS005G036082E2LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G036082E2LogH1 = N3.frac (2004509849576444022575892644511585964841332090522787902405173834359061397289152192718055132419) (5996974667367289990782467397076547874734167657638384332236250903718845567705089355160383030505) := by simp only [q11EdgeS005G036082E2LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (86933212522407906815521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (5996974667367289990782467397076547874734167657638384332236250903718845567705089355160383030505 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (173778757749912361946407186266203837205117777234970438840882946816614317014858728468331494594913933731267300650156035 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (398660324269260320289 : Int) * (2004509849576444022575892644511585964841332090522787902405173834359061397289152192718055132419 : Int) * (173778757749912361946407186266203837205117777234970438840882946816614317014858728468331494594913933731267300650156035 : Int) = (266372848877690466975792401586223360922922304887982042105235597378912443023143079899261098498850540728100082449697 : Int) * 86933212522407906815521 * 5996974667367289990782467397076547874734167657638384332236250903718845567705089355160383030505 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G036082E2LogY ^ 2) * q11EdgeS005G036082E2LogH1) = N3.frac (266372848877690466975792401586223360922922304887982042105235597378912443023143079899261098498850540728100082449697) (173778757749912361946407186266203837205117777234970438840882946816614317014858728468331494594913933731267300650156035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (173778757749912361946407186266203837205117777234970438840882946816614317014858728468331494594913933731267300650156035 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (173778757749912361946407186266203837205117777234970438840882946816614317014858728468331494594913933731267300650156035 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 173778757749912361946407186266203837205117777234970438840882946816614317014858728468331494594913933731267300650156035 + (266372848877690466975792401586223360922922304887982042105235597378912443023143079899261098498850540728100082449697 : Int) * 1) * (173778757749912361946407186266203837205117777234970438840882946816614317014858728468331494594913933731267300650156035 : Int) = (174045130598790052413382978667790060566040699539858420882988182413993229457881871548230755693412784271995400732605732 : Int) * 1 * 173778757749912361946407186266203837205117777234970438840882946816614317014858728468331494594913933731267300650156035 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G036082E2LogY ^ 2) * q11EdgeS005G036082E2LogH1)) = N3.frac (174045130598790052413382978667790060566040699539858420882988182413993229457881871548230755693412784271995400732605732) (173778757749912361946407186266203837205117777234970438840882946816614317014858728468331494594913933731267300650156035) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (173778757749912361946407186266203837205117777234970438840882946816614317014858728468331494594913933731267300650156035 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (173778757749912361946407186266203837205117777234970438840882946816614317014858728468331494594913933731267300650156035 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (174045130598790052413382978667790060566040699539858420882988182413993229457881871548230755693412784271995400732605732 : Int) * 173778757749912361946407186266203837205117777234970438840882946816614317014858728468331494594913933731267300650156035 = (174045130598790052413382978667790060566040699539858420882988182413993229457881871548230755693412784271995400732605732 : Int) * 173778757749912361946407186266203837205117777234970438840882946816614317014858728468331494594913933731267300650156035 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G036082E2LogY ^ 2) * q11EdgeS005G036082E2LogH1)) = q11EdgeS005G036082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G036082E2LogY ^ 2) 0 5 q11EdgeS005G036082E2LogH1 q11EdgeS005G036082E2LogH0 q11EdgeS005G036082E2LogH1_exact hBridge32
theorem q11EdgeS005G036082E2LogP0_exact : (q11EdgeS005G036082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G036082E2LogP0 := by
  have hBridge1 : q11EdgeS005G036082E2LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G036082E2LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G036082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G036082E2LogP1_exact : (q11EdgeS005G036082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G036082E2LogP1 := by
  have hBridge1 : q11EdgeS005G036082E2LogP1 = N3.frac (398660324269260320289) (86933212522407906815521) := by simp only [q11EdgeS005G036082E2LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082E2LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G036082E2LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082E2LogY = N3.frac (19966480017) (294844386961) := by simp only [q11EdgeS005G036082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (294844386961 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (294844386961 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (86933212522407906815521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (19966480017 : Int) * (19966480017 : Int) * (86933212522407906815521 : Int) = (398660324269260320289 : Int) * 294844386961 * 294844386961 := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082E2LogY * q11EdgeS005G036082E2LogY) = N3.frac (398660324269260320289) (86933212522407906815521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082E2LogY ^ 2) = (q11EdgeS005G036082E2LogY * q11EdgeS005G036082E2LogY) := pow_two q11EdgeS005G036082E2LogY
  have hBridge10 : (q11EdgeS005G036082E2LogY ^ 2) = N3.frac (398660324269260320289) (86933212522407906815521) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (86933212522407906815521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (86933212522407906815521 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (398660324269260320289 : Int) * (86933212522407906815521 : Int) = (398660324269260320289 : Int) * 1 * 86933212522407906815521 := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082E2LogP0 * (q11EdgeS005G036082E2LogY ^ 2)) = N3.frac (398660324269260320289) (86933212522407906815521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (86933212522407906815521 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (86933212522407906815521 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (398660324269260320289 : Int) * 86933212522407906815521 = (398660324269260320289 : Int) * 86933212522407906815521 := by decide +kernel
  have hBridge19 : (q11EdgeS005G036082E2LogP0 * (q11EdgeS005G036082E2LogY ^ 2)) = q11EdgeS005G036082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082E2LogY ^ 2) 0 q11EdgeS005G036082E2LogP0 q11EdgeS005G036082E2LogP1 q11EdgeS005G036082E2LogP0_exact hBridge19
theorem q11EdgeS005G036082E2LogP2_exact : (q11EdgeS005G036082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G036082E2LogP2 := by
  have hBridge1 : q11EdgeS005G036082E2LogP2 = N3.frac (158930054146471789126014147354134865043521) (7557383439466138900249885070278072483126501441) := by simp only [q11EdgeS005G036082E2LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082E2LogP1 = N3.frac (398660324269260320289) (86933212522407906815521) := by simp only [q11EdgeS005G036082E2LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082E2LogY = N3.frac (19966480017) (294844386961) := by simp only [q11EdgeS005G036082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (294844386961 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (294844386961 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (86933212522407906815521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (19966480017 : Int) * (19966480017 : Int) * (86933212522407906815521 : Int) = (398660324269260320289 : Int) * 294844386961 * 294844386961 := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082E2LogY * q11EdgeS005G036082E2LogY) = N3.frac (398660324269260320289) (86933212522407906815521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082E2LogY ^ 2) = (q11EdgeS005G036082E2LogY * q11EdgeS005G036082E2LogY) := pow_two q11EdgeS005G036082E2LogY
  have hBridge10 : (q11EdgeS005G036082E2LogY ^ 2) = N3.frac (398660324269260320289) (86933212522407906815521) := hBridge9.trans hBridge8
  have hInt11 : (86933212522407906815521 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (86933212522407906815521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (7557383439466138900249885070278072483126501441 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (398660324269260320289 : Int) * (398660324269260320289 : Int) * (7557383439466138900249885070278072483126501441 : Int) = (158930054146471789126014147354134865043521 : Int) * 86933212522407906815521 * 86933212522407906815521 := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082E2LogP1 * (q11EdgeS005G036082E2LogY ^ 2)) = N3.frac (158930054146471789126014147354134865043521) (7557383439466138900249885070278072483126501441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7557383439466138900249885070278072483126501441 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (7557383439466138900249885070278072483126501441 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (158930054146471789126014147354134865043521 : Int) * 7557383439466138900249885070278072483126501441 = (158930054146471789126014147354134865043521 : Int) * 7557383439466138900249885070278072483126501441 := by decide +kernel
  have hBridge19 : (q11EdgeS005G036082E2LogP1 * (q11EdgeS005G036082E2LogY ^ 2)) = q11EdgeS005G036082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082E2LogY ^ 2) 1 q11EdgeS005G036082E2LogP1 q11EdgeS005G036082E2LogP2 q11EdgeS005G036082E2LogP1_exact hBridge19
theorem q11EdgeS005G036082E2LogP3_exact : (q11EdgeS005G036082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G036082E2LogP3 := by
  have hBridge1 : q11EdgeS005G036082E2LogP3 = N3.frac (63359106922163544192863583272156584736465951630924254384297569) (656987620656435883450658392511668972502319778613338392410600127665761) := by simp only [q11EdgeS005G036082E2LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082E2LogP2 = N3.frac (158930054146471789126014147354134865043521) (7557383439466138900249885070278072483126501441) := by simp only [q11EdgeS005G036082E2LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082E2LogY = N3.frac (19966480017) (294844386961) := by simp only [q11EdgeS005G036082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (294844386961 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (294844386961 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (86933212522407906815521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (19966480017 : Int) * (19966480017 : Int) * (86933212522407906815521 : Int) = (398660324269260320289 : Int) * 294844386961 * 294844386961 := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082E2LogY * q11EdgeS005G036082E2LogY) = N3.frac (398660324269260320289) (86933212522407906815521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082E2LogY ^ 2) = (q11EdgeS005G036082E2LogY * q11EdgeS005G036082E2LogY) := pow_two q11EdgeS005G036082E2LogY
  have hBridge10 : (q11EdgeS005G036082E2LogY ^ 2) = N3.frac (398660324269260320289) (86933212522407906815521) := hBridge9.trans hBridge8
  have hInt11 : (7557383439466138900249885070278072483126501441 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (86933212522407906815521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (656987620656435883450658392511668972502319778613338392410600127665761 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (158930054146471789126014147354134865043521 : Int) * (398660324269260320289 : Int) * (656987620656435883450658392511668972502319778613338392410600127665761 : Int) = (63359106922163544192863583272156584736465951630924254384297569 : Int) * 7557383439466138900249885070278072483126501441 * 86933212522407906815521 := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082E2LogP2 * (q11EdgeS005G036082E2LogY ^ 2)) = N3.frac (63359106922163544192863583272156584736465951630924254384297569) (656987620656435883450658392511668972502319778613338392410600127665761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (656987620656435883450658392511668972502319778613338392410600127665761 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (656987620656435883450658392511668972502319778613338392410600127665761 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (63359106922163544192863583272156584736465951630924254384297569 : Int) * 656987620656435883450658392511668972502319778613338392410600127665761 = (63359106922163544192863583272156584736465951630924254384297569 : Int) * 656987620656435883450658392511668972502319778613338392410600127665761 := by decide +kernel
  have hBridge19 : (q11EdgeS005G036082E2LogP2 * (q11EdgeS005G036082E2LogY ^ 2)) = q11EdgeS005G036082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082E2LogY ^ 2) 2 q11EdgeS005G036082E2LogP2 q11EdgeS005G036082E2LogP3 q11EdgeS005G036082E2LogP2_exact hBridge19
theorem q11EdgeS005G036082E2LogP4_exact : (q11EdgeS005G036082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G036082E2LogP4 := by
  have hBridge1 : q11EdgeS005G036082E2LogP4 = N3.frac (25258762111000454732002067497288778669718075554053782466388336022566831921224077441) (57114044451117047531261594257871884521277787215603660307011913368750910168619898620575076481) := by simp only [q11EdgeS005G036082E2LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082E2LogP3 = N3.frac (63359106922163544192863583272156584736465951630924254384297569) (656987620656435883450658392511668972502319778613338392410600127665761) := by simp only [q11EdgeS005G036082E2LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082E2LogY = N3.frac (19966480017) (294844386961) := by simp only [q11EdgeS005G036082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (294844386961 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (294844386961 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (86933212522407906815521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (19966480017 : Int) * (19966480017 : Int) * (86933212522407906815521 : Int) = (398660324269260320289 : Int) * 294844386961 * 294844386961 := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082E2LogY * q11EdgeS005G036082E2LogY) = N3.frac (398660324269260320289) (86933212522407906815521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082E2LogY ^ 2) = (q11EdgeS005G036082E2LogY * q11EdgeS005G036082E2LogY) := pow_two q11EdgeS005G036082E2LogY
  have hBridge10 : (q11EdgeS005G036082E2LogY ^ 2) = N3.frac (398660324269260320289) (86933212522407906815521) := hBridge9.trans hBridge8
  have hInt11 : (656987620656435883450658392511668972502319778613338392410600127665761 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (86933212522407906815521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (57114044451117047531261594257871884521277787215603660307011913368750910168619898620575076481 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (63359106922163544192863583272156584736465951630924254384297569 : Int) * (398660324269260320289 : Int) * (57114044451117047531261594257871884521277787215603660307011913368750910168619898620575076481 : Int) = (25258762111000454732002067497288778669718075554053782466388336022566831921224077441 : Int) * 656987620656435883450658392511668972502319778613338392410600127665761 * 86933212522407906815521 := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082E2LogP3 * (q11EdgeS005G036082E2LogY ^ 2)) = N3.frac (25258762111000454732002067497288778669718075554053782466388336022566831921224077441) (57114044451117047531261594257871884521277787215603660307011913368750910168619898620575076481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (57114044451117047531261594257871884521277787215603660307011913368750910168619898620575076481 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (57114044451117047531261594257871884521277787215603660307011913368750910168619898620575076481 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (25258762111000454732002067497288778669718075554053782466388336022566831921224077441 : Int) * 57114044451117047531261594257871884521277787215603660307011913368750910168619898620575076481 = (25258762111000454732002067497288778669718075554053782466388336022566831921224077441 : Int) * 57114044451117047531261594257871884521277787215603660307011913368750910168619898620575076481 := by decide +kernel
  have hBridge19 : (q11EdgeS005G036082E2LogP3 * (q11EdgeS005G036082E2LogY ^ 2)) = q11EdgeS005G036082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082E2LogY ^ 2) 3 q11EdgeS005G036082E2LogP3 q11EdgeS005G036082E2LogP4 q11EdgeS005G036082E2LogP3_exact hBridge19
theorem q11EdgeS005G036082E2LogP5_exact : (q11EdgeS005G036082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G036082E2LogP5 := by
  have hBridge1 : q11EdgeS005G036082E2LogP5 = N3.frac (10069666293811547623718917608502535978564270172769480800493115747809020259858834684246975192702199500449) (4965107364283210341325919607605823920146222206713441109739512766188980486138820813380899845568969535179065732861601) := by simp only [q11EdgeS005G036082E2LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082E2LogP4 = N3.frac (25258762111000454732002067497288778669718075554053782466388336022566831921224077441) (57114044451117047531261594257871884521277787215603660307011913368750910168619898620575076481) := by simp only [q11EdgeS005G036082E2LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082E2LogY = N3.frac (19966480017) (294844386961) := by simp only [q11EdgeS005G036082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (294844386961 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (294844386961 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (86933212522407906815521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (19966480017 : Int) * (19966480017 : Int) * (86933212522407906815521 : Int) = (398660324269260320289 : Int) * 294844386961 * 294844386961 := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082E2LogY * q11EdgeS005G036082E2LogY) = N3.frac (398660324269260320289) (86933212522407906815521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082E2LogY ^ 2) = (q11EdgeS005G036082E2LogY * q11EdgeS005G036082E2LogY) := pow_two q11EdgeS005G036082E2LogY
  have hBridge10 : (q11EdgeS005G036082E2LogY ^ 2) = N3.frac (398660324269260320289) (86933212522407906815521) := hBridge9.trans hBridge8
  have hInt11 : (57114044451117047531261594257871884521277787215603660307011913368750910168619898620575076481 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (86933212522407906815521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4965107364283210341325919607605823920146222206713441109739512766188980486138820813380899845568969535179065732861601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (25258762111000454732002067497288778669718075554053782466388336022566831921224077441 : Int) * (398660324269260320289 : Int) * (4965107364283210341325919607605823920146222206713441109739512766188980486138820813380899845568969535179065732861601 : Int) = (10069666293811547623718917608502535978564270172769480800493115747809020259858834684246975192702199500449 : Int) * 57114044451117047531261594257871884521277787215603660307011913368750910168619898620575076481 * 86933212522407906815521 := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082E2LogP4 * (q11EdgeS005G036082E2LogY ^ 2)) = N3.frac (10069666293811547623718917608502535978564270172769480800493115747809020259858834684246975192702199500449) (4965107364283210341325919607605823920146222206713441109739512766188980486138820813380899845568969535179065732861601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4965107364283210341325919607605823920146222206713441109739512766188980486138820813380899845568969535179065732861601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4965107364283210341325919607605823920146222206713441109739512766188980486138820813380899845568969535179065732861601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (10069666293811547623718917608502535978564270172769480800493115747809020259858834684246975192702199500449 : Int) * 4965107364283210341325919607605823920146222206713441109739512766188980486138820813380899845568969535179065732861601 = (10069666293811547623718917608502535978564270172769480800493115747809020259858834684246975192702199500449 : Int) * 4965107364283210341325919607605823920146222206713441109739512766188980486138820813380899845568969535179065732861601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G036082E2LogP4 * (q11EdgeS005G036082E2LogY ^ 2)) = q11EdgeS005G036082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082E2LogY ^ 2) 4 q11EdgeS005G036082E2LogP4 q11EdgeS005G036082E2LogP5 q11EdgeS005G036082E2LogP4_exact hBridge19
theorem q11EdgeS005G036082E2LogP6_exact : (q11EdgeS005G036082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G036082E2LogP6 := by
  have hBridge1 : q11EdgeS005G036082E2LogP6 = N3.frac (4014376429974152342088258670504258756609883749156778618327804650296058762312493774657216663349264011528068218361673539309761) (431632733695804897932598958540180809786898037937935685243935520514300349566299257833501164489564446491876755725733595231763231746531709121) := by simp only [q11EdgeS005G036082E2LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082E2LogP5 = N3.frac (10069666293811547623718917608502535978564270172769480800493115747809020259858834684246975192702199500449) (4965107364283210341325919607605823920146222206713441109739512766188980486138820813380899845568969535179065732861601) := by simp only [q11EdgeS005G036082E2LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082E2LogY = N3.frac (19966480017) (294844386961) := by simp only [q11EdgeS005G036082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (294844386961 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (294844386961 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (86933212522407906815521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (19966480017 : Int) * (19966480017 : Int) * (86933212522407906815521 : Int) = (398660324269260320289 : Int) * 294844386961 * 294844386961 := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082E2LogY * q11EdgeS005G036082E2LogY) = N3.frac (398660324269260320289) (86933212522407906815521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082E2LogY ^ 2) = (q11EdgeS005G036082E2LogY * q11EdgeS005G036082E2LogY) := pow_two q11EdgeS005G036082E2LogY
  have hBridge10 : (q11EdgeS005G036082E2LogY ^ 2) = N3.frac (398660324269260320289) (86933212522407906815521) := hBridge9.trans hBridge8
  have hInt11 : (4965107364283210341325919607605823920146222206713441109739512766188980486138820813380899845568969535179065732861601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (86933212522407906815521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (431632733695804897932598958540180809786898037937935685243935520514300349566299257833501164489564446491876755725733595231763231746531709121 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (10069666293811547623718917608502535978564270172769480800493115747809020259858834684246975192702199500449 : Int) * (398660324269260320289 : Int) * (431632733695804897932598958540180809786898037937935685243935520514300349566299257833501164489564446491876755725733595231763231746531709121 : Int) = (4014376429974152342088258670504258756609883749156778618327804650296058762312493774657216663349264011528068218361673539309761 : Int) * 4965107364283210341325919607605823920146222206713441109739512766188980486138820813380899845568969535179065732861601 * 86933212522407906815521 := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082E2LogP5 * (q11EdgeS005G036082E2LogY ^ 2)) = N3.frac (4014376429974152342088258670504258756609883749156778618327804650296058762312493774657216663349264011528068218361673539309761) (431632733695804897932598958540180809786898037937935685243935520514300349566299257833501164489564446491876755725733595231763231746531709121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (431632733695804897932598958540180809786898037937935685243935520514300349566299257833501164489564446491876755725733595231763231746531709121 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (431632733695804897932598958540180809786898037937935685243935520514300349566299257833501164489564446491876755725733595231763231746531709121 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4014376429974152342088258670504258756609883749156778618327804650296058762312493774657216663349264011528068218361673539309761 : Int) * 431632733695804897932598958540180809786898037937935685243935520514300349566299257833501164489564446491876755725733595231763231746531709121 = (4014376429974152342088258670504258756609883749156778618327804650296058762312493774657216663349264011528068218361673539309761 : Int) * 431632733695804897932598958540180809786898037937935685243935520514300349566299257833501164489564446491876755725733595231763231746531709121 := by decide +kernel
  have hBridge19 : (q11EdgeS005G036082E2LogP5 * (q11EdgeS005G036082E2LogY ^ 2)) = q11EdgeS005G036082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082E2LogY ^ 2) 5 q11EdgeS005G036082E2LogP5 q11EdgeS005G036082E2LogP6 q11EdgeS005G036082E2LogP5_exact hBridge19
def q11EdgeS005G036082E2LogPositive : QI := ⟨((1673390037379 : Rat) / 1099511627776), ((1673390037381 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G036082E2LogPositive_exact : logPos q11EdgeS005G036082E2LogArgument q11EdgeS005G036082E2LogK = q11EdgeS005G036082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G036082E2LogArgument q11EdgeS005G036082E2LogK q11EdgeS005G036082E2LogDown q11EdgeS005G036082E2LogUp q11EdgeS005G036082E2LogY q11EdgeS005G036082E2LogH0 q11EdgeS005G036082E2LogP6 q11EdgeS005G036082E2LogPositive
    q11EdgeS005G036082E2LogDown_exact q11EdgeS005G036082E2LogUp_exact q11EdgeS005G036082E2LogY_exact q11EdgeS005G036082E2LogH0_exact q11EdgeS005G036082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082E2LogDown = N3.frac (157405433489) (137438953472) := by simp only [q11EdgeS005G036082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G036082E2LogUp = N3.frac (1259243467913) (1099511627776) := by simp only [q11EdgeS005G036082E2LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G036082E2LogY = N3.frac (19966480017) (294844386961) := by simp only [q11EdgeS005G036082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G036082E2LogH0 = N3.frac (174045130598790052413382978667790060566040699539858420882988182413993229457881871548230755693412784271995400732605732) (173778757749912361946407186266203837205117777234970438840882946816614317014858728468331494594913933731267300650156035) := by simp only [q11EdgeS005G036082E2LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G036082E2LogP6 = N3.frac (4014376429974152342088258670504258756609883749156778618327804650296058762312493774657216663349264011528068218361673539309761) (431632733695804897932598958540180809786898037937935685243935520514300349566299257833501164489564446491876755725733595231763231746531709121) := by simp only [q11EdgeS005G036082E2LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (137438953472 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 137438953472 < (157405433489 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G036082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (294844386961 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 294844386961 ≤ (19966480017 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G036082E2LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (294844386961 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (173778757749912361946407186266203837205117777234970438840882946816614317014858728468331494594913933731267300650156035 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (51237691295617038109563971571143808933408794640647820690997275878103814789821733323265158026366283819552486577820532868569459635 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (19966480017 : Int) * (174045130598790052413382978667790060566040699539858420882988182413993229457881871548230755693412784271995400732605732 : Int) * (51237691295617038109563971571143808933408794640647820690997275878103814789821733323265158026366283819552486577820532868569459635 : Int) = (3475068622156896825890193866938367525843071336171284255569359039416146637144094131414310235257335335699128061443479508317657444 : Int) * 294844386961 * 173778757749912361946407186266203837205117777234970438840882946816614317014858728468331494594913933731267300650156035 := by decide +kernel
  have hBridge21 : (q11EdgeS005G036082E2LogY * q11EdgeS005G036082E2LogH0) = N3.frac (3475068622156896825890193866938367525843071336171284255569359039416146637144094131414310235257335335699128061443479508317657444) (51237691295617038109563971571143808933408794640647820690997275878103814789821733323265158026366283819552486577820532868569459635) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (51237691295617038109563971571143808933408794640647820690997275878103814789821733323265158026366283819552486577820532868569459635 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (51237691295617038109563971571143808933408794640647820690997275878103814789821733323265158026366283819552486577820532868569459635 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (3475068622156896825890193866938367525843071336171284255569359039416146637144094131414310235257335335699128061443479508317657444 : Int) * (51237691295617038109563971571143808933408794640647820690997275878103814789821733323265158026366283819552486577820532868569459635 : Int) = (6950137244313793651780387733876735051686142672342568511138718078832293274288188262828620470514670671398256122886959016635314888 : Int) * 1 * 51237691295617038109563971571143808933408794640647820690997275878103814789821733323265158026366283819552486577820532868569459635 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G036082E2LogY * q11EdgeS005G036082E2LogH0)) = N3.frac (6950137244313793651780387733876735051686142672342568511138718078832293274288188262828620470514670671398256122886959016635314888) (51237691295617038109563971571143808933408794640647820690997275878103814789821733323265158026366283819552486577820532868569459635) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (294844386961 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (431632733695804897932598958540180809786898037937935685243935520514300349566299257833501164489564446491876755725733595231763231746531709121 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (127264488758840162988398316228246666347714501045624367681593622289051326001703506901387927852205251707798689108319468538111742779406315113728817171281 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (19966480017 : Int) * (4014376429974152342088258670504258756609883749156778618327804650296058762312493774657216663349264011528068218361673539309761 : Int) * (127264488758840162988398316228246666347714501045624367681593622289051326001703506901387927852205251707798689108319468538111742779406315113728817171281 : Int) = (80152966769794712564818964794950269777248510542231860882934981505615930411570159661130217533602496177832431716531147201306006979545937 : Int) * 294844386961 * 431632733695804897932598958540180809786898037937935685243935520514300349566299257833501164489564446491876755725733595231763231746531709121 := by decide +kernel
  have hBridge31 : (q11EdgeS005G036082E2LogY * q11EdgeS005G036082E2LogP6) = N3.frac (80152966769794712564818964794950269777248510542231860882934981505615930411570159661130217533602496177832431716531147201306006979545937) (127264488758840162988398316228246666347714501045624367681593622289051326001703506901387927852205251707798689108319468538111742779406315113728817171281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (294844386961 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (294844386961 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (86933212522407906815521 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (19966480017 : Int) * (19966480017 : Int) * (86933212522407906815521 : Int) = (398660324269260320289 : Int) * 294844386961 * 294844386961 := by decide +kernel
  have hBridge36 : (q11EdgeS005G036082E2LogY * q11EdgeS005G036082E2LogY) = N3.frac (398660324269260320289) (86933212522407906815521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G036082E2LogY ^ 2) = (q11EdgeS005G036082E2LogY * q11EdgeS005G036082E2LogY) := pow_two q11EdgeS005G036082E2LogY
  have hBridge38 : (q11EdgeS005G036082E2LogY ^ 2) = N3.frac (398660324269260320289) (86933212522407906815521) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (86933212522407906815521 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (86933212522407906815521 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 86933212522407906815521 - (398660324269260320289 : Int) * 1) * (86933212522407906815521 : Int) = (86534552198138646495232 : Int) * 1 * 86933212522407906815521 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G036082E2LogY ^ 2)) = N3.frac (86534552198138646495232) (86933212522407906815521) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (127264488758840162988398316228246666347714501045624367681593622289051326001703506901387927852205251707798689108319468538111742779406315113728817171281 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (86933212522407906815521 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (126680876340933907406632434186288217948303989130213533530619989810697325455660334015639510144532740162780622350542240947716689053739295502798424113152 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (86534552198138646495232 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (80152966769794712564818964794950269777248510542231860882934981505615930411570159661130217533602496177832431716531147201306006979545937 : Int) * 86933212522407906815521 * (126680876340933907406632434186288217948303989130213533530619989810697325455660334015639510144532740162780622350542240947716689053739295502798424113152 : Int) = (80152966769794712564818964794950269777248510542231860882934981505615930411570159661130217533602496177832431716531147201306006979545937 : Int) * 127264488758840162988398316228246666347714501045624367681593622289051326001703506901387927852205251707798689108319468538111742779406315113728817171281 * (86534552198138646495232 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G036082E2LogY * q11EdgeS005G036082E2LogP6) / ((1 : Rat) - (q11EdgeS005G036082E2LogY ^ 2))) = N3.frac (80152966769794712564818964794950269777248510542231860882934981505615930411570159661130217533602496177832431716531147201306006979545937) (126680876340933907406632434186288217948303989130213533530619989810697325455660334015639510144532740162780622350542240947716689053739295502798424113152) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (126680876340933907406632434186288217948303989130213533530619989810697325455660334015639510144532740162780622350542240947716689053739295502798424113152 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (63340438170466953703316217093144108974151994565106766765309994905348662727830167007819755072266370081390311175271120473858344526869647751399212056576 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (80152966769794712564818964794950269777248510542231860882934981505615930411570159661130217533602496177832431716531147201306006979545937 : Int) * (63340438170466953703316217093144108974151994565106766765309994905348662727830167007819755072266370081390311175271120473858344526869647751399212056576 : Int) = (80152966769794712564818964794950269777248510542231860882934981505615930411570159661130217533602496177832431716531147201306006979545937 : Int) * 1 * 126680876340933907406632434186288217948303989130213533530619989810697325455660334015639510144532740162780622350542240947716689053739295502798424113152 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G036082E2LogY * q11EdgeS005G036082E2LogP6) / ((1 : Rat) - (q11EdgeS005G036082E2LogY ^ 2)))) = N3.frac (80152966769794712564818964794950269777248510542231860882934981505615930411570159661130217533602496177832431716531147201306006979545937) (63340438170466953703316217093144108974151994565106766765309994905348662727830167007819755072266370081390311175271120473858344526869647751399212056576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS005G036082E2LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS005G036082E2LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS005G036082E2LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G036082E2LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1259243467913 : Int) * 137438953472 - (157405433489 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := by decide +kernel
  have hBridge70 : (q11EdgeS005G036082E2LogUp - q11EdgeS005G036082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1259243467912 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (157405433489 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 137438953472 * (1259243467912 : Int) = (1 : Int) * 1099511627776 * (157405433489 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G036082E2LogUp - q11EdgeS005G036082E2LogDown) / q11EdgeS005G036082E2LogDown) = N3.frac (1) (1259243467912) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (51237691295617038109563971571143808933408794640647820690997275878103814789821733323265158026366283819552486577820532868569459635 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (63340438170466953703316217093144108974151994565106766765309994905348662727830167007819755072266370081390311175271120473858344526869647751399212056576 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (2216915335966343379616067598260043814095319809778736836785849821687203195474055845273691427529322952848660891134489216585042058440437671298972421980160 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((6950137244313793651780387733876735051686142672342568511138718078832293274288188262828620470514670671398256122886959016635314888 : Int) * 63340438170466953703316217093144108974151994565106766765309994905348662727830167007819755072266370081390311175271120473858344526869647751399212056576 - (80152966769794712564818964794950269777248510542231860882934981505615930411570159661130217533602496177832431716531147201306006979545937 : Int) * 51237691295617038109563971571143808933408794640647820690997275878103814789821733323265158026366283819552486577820532868569459635) * (2216915335966343379616067598260043814095319809778736836785849821687203195474055845273691427529322952848660891134489216585042058440437671298972421980160 : Int) = (300713507076146928457011305185304563148335573252719064211184001722303891699118789579523307142541498357281548910615138882305105447436669998906671199213 : Int) * 51237691295617038109563971571143808933408794640647820690997275878103814789821733323265158026366283819552486577820532868569459635 * 63340438170466953703316217093144108974151994565106766765309994905348662727830167007819755072266370081390311175271120473858344526869647751399212056576 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G036082E2LogY * q11EdgeS005G036082E2LogH0)) - ((2 : Rat) * ((q11EdgeS005G036082E2LogY * q11EdgeS005G036082E2LogP6) / ((1 : Rat) - (q11EdgeS005G036082E2LogY ^ 2))))) = N3.frac (300713507076146928457011305185304563148335573252719064211184001722303891699118789579523307142541498357281548910615138882305105447436669998906671199213) (2216915335966343379616067598260043814095319809778736836785849821687203195474055845273691427529322952848660891134489216585042058440437671298972421980160) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G036082E2LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (2216915335966343379616067598260043814095319809778736836785849821687203195474055845273691427529322952848660891134489216585042058440437671298972421980160 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (211421521755823457681280860734943753633052807786821063688836080712051696345716080214852469208652777943483437646340295465950208515208975915810816000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((300713507076146928457011305185304563148335573252719064211184001722303891699118789579523307142541498357281548910615138882305105447436669998906671199213 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 2216915335966343379616067598260043814095319809778736836785849821687203195474055845273691427529322952848660891134489216585042058440437671298972421980160) * (211421521755823457681280860734943753633052807786821063688836080712051696345716080214852469208652777943483437646340295465950208515208975915810816000000000000000000000 : Int) = (321770738258981379789356049234993556969316720635263075123586358842584264574303672291337686353895176828889886969533785804346504641354409853647704146066755883909336669 : Int) * 2216915335966343379616067598260043814095319809778736836785849821687203195474055845273691427529322952848660891134489216585042058440437671298972421980160 * 500000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G036082E2LogY * q11EdgeS005G036082E2LogH0)) - ((2 : Rat) * ((q11EdgeS005G036082E2LogY * q11EdgeS005G036082E2LogP6) / ((1 : Rat) - (q11EdgeS005G036082E2LogY ^ 2))))) + ((q11EdgeS005G036082E2LogK : Rat) * L2.lo)) = N3.frac (321770738258981379789356049234993556969316720635263075123586358842584264574303672291337686353895176828889886969533785804346504641354409853647704146066755883909336669) (211421521755823457681280860734943753633052807786821063688836080712051696345716080214852469208652777943483437646340295465950208515208975915810816000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (51237691295617038109563971571143808933408794640647820690997275878103814789821733323265158026366283819552486577820532868569459635 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (63340438170466953703316217093144108974151994565106766765309994905348662727830167007819755072266370081390311175271120473858344526869647751399212056576 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (2216915335966343379616067598260043814095319809778736836785849821687203195474055845273691427529322952848660891134489216585042058440437671298972421980160 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((6950137244313793651780387733876735051686142672342568511138718078832293274288188262828620470514670671398256122886959016635314888 : Int) * 63340438170466953703316217093144108974151994565106766765309994905348662727830167007819755072266370081390311175271120473858344526869647751399212056576 + (80152966769794712564818964794950269777248510542231860882934981505615930411570159661130217533602496177832431716531147201306006979545937 : Int) * 51237691295617038109563971571143808933408794640647820690997275878103814789821733323265158026366283819552486577820532868569459635) * (2216915335966343379616067598260043814095319809778736836785849821687203195474055845273691427529322952848660891134489216585042058440437671298972421980160 : Int) = (300713507076152539164685190815184100475871219771603471606921957952565697147824182694652117053717777472508901085347587152525262627740761419395239414803 : Int) * 51237691295617038109563971571143808933408794640647820690997275878103814789821733323265158026366283819552486577820532868569459635 * 63340438170466953703316217093144108974151994565106766765309994905348662727830167007819755072266370081390311175271120473858344526869647751399212056576 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G036082E2LogY * q11EdgeS005G036082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G036082E2LogY * q11EdgeS005G036082E2LogP6) / ((1 : Rat) - (q11EdgeS005G036082E2LogY ^ 2))))) = N3.frac (300713507076152539164685190815184100475871219771603471606921957952565697147824182694652117053717777472508901085347587152525262627740761419395239414803) (2216915335966343379616067598260043814095319809778736836785849821687203195474055845273691427529322952848660891134489216585042058440437671298972421980160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (2216915335966343379616067598260043814095319809778736836785849821687203195474055845273691427529322952848660891134489216585042058440437671298972421980160 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1259243467912 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (2216915335966343379616067598260043814095319809778736836785849821687203195474055845273691427529322952848660891134489216585042058440437671298972421980160 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((300713507076152539164685190815184100475871219771603471606921957952565697147824182694652117053717777472508901085347587152525262627740761419395239414803 : Int) * 1259243467912 + (1 : Int) * 2216915335966343379616067598260043814095319809778736836785849821687203195474055845273691427529322952848660891134489216585042058440437671298972421980160) * (2216915335966343379616067598260043814095319809778736836785849821687203195474055845273691427529322952848660891134489216585042058440437671298972421980160 : Int) = (300713507077913052832182943189751803857614710945058378925164857649537740519996547230773120720065435469785021843123842314183007808763152582888976190483 : Int) * 2216915335966343379616067598260043814095319809778736836785849821687203195474055845273691427529322952848660891134489216585042058440437671298972421980160 * 1259243467912 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G036082E2LogY * q11EdgeS005G036082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G036082E2LogY * q11EdgeS005G036082E2LogP6) / ((1 : Rat) - (q11EdgeS005G036082E2LogY ^ 2))))) + ((q11EdgeS005G036082E2LogUp - q11EdgeS005G036082E2LogDown) / q11EdgeS005G036082E2LogDown)) = N3.frac (300713507077913052832182943189751803857614710945058378925164857649537740519996547230773120720065435469785021843123842314183007808763152582888976190483) (2216915335966343379616067598260043814095319809778736836785849821687203195474055845273691427529322952848660891134489216585042058440437671298972421980160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G036082E2LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (2216915335966343379616067598260043814095319809778736836785849821687203195474055845273691427529322952848660891134489216585042058440437671298972421980160 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (211421521755823457681280860734943753633052807786821063688836080712051696345716080214852469208652777943483437646340295465950208515208975915810816000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((300713507077913052832182943189751803857614710945058378925164857649537740519996547230773120720065435469785021843123842314183007808763152582888976190483 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 2216915335966343379616067598260043814095319809778736836785849821687203195474055845273691427529322952848660891134489216585042058440437671298972421980160) * (211421521755823457681280860734943753633052807786821063688836080712051696345716080214852469208652777943483437646340295465950208515208975915810816000000000000000000000 : Int) = (321770738259149810535396915006895634402760865159728579039580191959763307628355019765876891902035898035845878312800020139060938706562412041105016644936735298143302051 : Int) * 2216915335966343379616067598260043814095319809778736836785849821687203195474055845273691427529322952848660891134489216585042058440437671298972421980160 * 250000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G036082E2LogY * q11EdgeS005G036082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G036082E2LogY * q11EdgeS005G036082E2LogP6) / ((1 : Rat) - (q11EdgeS005G036082E2LogY ^ 2))))) + ((q11EdgeS005G036082E2LogUp - q11EdgeS005G036082E2LogDown) / q11EdgeS005G036082E2LogDown)) + ((q11EdgeS005G036082E2LogK : Rat) * L2.hi)) = N3.frac (321770738259149810535396915006895634402760865159728579039580191959763307628355019765876891902035898035845878312800020139060938706562412041105016644936735298143302051) (211421521755823457681280860734943753633052807786821063688836080712051696345716080214852469208652777943483437646340295465950208515208975915810816000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (211421521755823457681280860734943753633052807786821063688836080712051696345716080214852469208652777943483437646340295465950208515208975915810816000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (1673390037379 : Int) * 211421521755823457681280860734943753633052807786821063688836080712051696345716080214852469208652777943483437646340295465950208515208975915810816000000000000000000000 ≤ (321770738258981379789356049234993556969316720635263075123586358842584264574303672291337686353895176828889886969533785804346504641354409853647704146066755883909336669 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (321770738258981379789356049234993556969316720635263075123586358842584264574303672291337686353895176828889886969533785804346504641354409853647704146066755883909336669 : Int) * 1099511627776 < ((1673390037379 : Int)+1) * 211421521755823457681280860734943753633052807786821063688836080712051696345716080214852469208652777943483437646340295465950208515208975915810816000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G036082E2LogY * q11EdgeS005G036082E2LogH0)) - ((2 : Rat) * ((q11EdgeS005G036082E2LogY * q11EdgeS005G036082E2LogP6) / ((1 : Rat) - (q11EdgeS005G036082E2LogY ^ 2))))) + ((q11EdgeS005G036082E2LogK : Rat) * L2.lo))) = N3.frac (1673390037379) 1099511627776 := root129_rdn_cert (1673390037379 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (211421521755823457681280860734943753633052807786821063688836080712051696345716080214852469208652777943483437646340295465950208515208975915810816000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((1673390037381 : Int)-1) * 211421521755823457681280860734943753633052807786821063688836080712051696345716080214852469208652777943483437646340295465950208515208975915810816000000000000000000000 < (321770738259149810535396915006895634402760865159728579039580191959763307628355019765876891902035898035845878312800020139060938706562412041105016644936735298143302051 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (321770738259149810535396915006895634402760865159728579039580191959763307628355019765876891902035898035845878312800020139060938706562412041105016644936735298143302051 : Int) * 1099511627776 ≤ (1673390037381 : Int) * 211421521755823457681280860734943753633052807786821063688836080712051696345716080214852469208652777943483437646340295465950208515208975915810816000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G036082E2LogY * q11EdgeS005G036082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G036082E2LogY * q11EdgeS005G036082E2LogP6) / ((1 : Rat) - (q11EdgeS005G036082E2LogY ^ 2))))) + ((q11EdgeS005G036082E2LogUp - q11EdgeS005G036082E2LogDown) / q11EdgeS005G036082E2LogDown)) + ((q11EdgeS005G036082E2LogK : Rat) * L2.hi))) = N3.frac (1673390037381) 1099511627776 := root129_rup_cert (1673390037381 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G036082E2LogPositive.lo = N3.frac (1673390037379) (1099511627776) := by simp only [q11EdgeS005G036082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G036082E2LogPositive.hi = N3.frac (1673390037381) (1099511627776) := by simp only [q11EdgeS005G036082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1673390037379 : Int) * 1099511627776 = (1673390037379 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G036082E2LogY * q11EdgeS005G036082E2LogH0)) - ((2 : Rat) * ((q11EdgeS005G036082E2LogY * q11EdgeS005G036082E2LogP6) / ((1 : Rat) - (q11EdgeS005G036082E2LogY ^ 2))))) + ((q11EdgeS005G036082E2LogK : Rat) * L2.lo))) = q11EdgeS005G036082E2LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1673390037381 : Int) * 1099511627776 = (1673390037381 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G036082E2LogY * q11EdgeS005G036082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G036082E2LogY * q11EdgeS005G036082E2LogP6) / ((1 : Rat) - (q11EdgeS005G036082E2LogY ^ 2))))) + ((q11EdgeS005G036082E2LogUp - q11EdgeS005G036082E2LogDown) / q11EdgeS005G036082E2LogDown)) + ((q11EdgeS005G036082E2LogK : Rat) * L2.hi))) = q11EdgeS005G036082E2LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G036082E2LogValue : QI := ⟨((1673390037379 : Rat) / 1099511627776), ((1673390037381 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G036082E2LogValue_exact : logI q11EdgeS005G036082E2LogArgument = q11EdgeS005G036082E2LogValue := by
  refine q11LogI082_exact q11EdgeS005G036082E2LogArgument q11EdgeS005G036082E2LogK q11EdgeS005G036082E2LogPositive q11EdgeS005G036082E2LogValue q11EdgeS005G036082E2LogK_exact q11EdgeS005G036082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082E2LogArgument = N3.frac (2113562749203147764629117520023302549105846321041) (461365668752683275891641698903748484426025000000) := by simp only [q11EdgeS005G036082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (461365668752683275891641698903748484426025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 461365668752683275891641698903748484426025000000 < (2113562749203147764629117520023302549105846321041 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G036082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G036082E2LogPositive.lo = N3.frac (1673390037379) (1099511627776) := by simp only [q11EdgeS005G036082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G036082E2LogPositive.hi = N3.frac (1673390037381) (1099511627776) := by simp only [q11EdgeS005G036082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G036082E2LogValue.lo = N3.frac (1673390037379) (1099511627776) := by simp only [q11EdgeS005G036082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G036082E2LogValue.hi = N3.frac (1673390037381) (1099511627776) := by simp only [q11EdgeS005G036082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1673390037379 : Int) * 1099511627776 = (1673390037379 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G036082E2LogPositive.lo = q11EdgeS005G036082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1673390037381 : Int) * 1099511627776 = (1673390037381 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G036082E2LogPositive.hi = q11EdgeS005G036082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G036082E2AtanMagnitude : Rat := ((1447716776357063500298071 : Rat) / 132961966958450000000000)
def q11EdgeS005G036082E2AtanReduced : Rat := ((132961966958450000000000 : Rat) / 1447716776357063500298071)
def q11EdgeS005G036082E2AtanRatio : Rat := ((132961966958450000000000 : Rat) / 1447716776357063500298071)
def q11EdgeS005G036082E2AtanDown : Rat := ((100981926237 : Rat) / 1099511627776)
def q11EdgeS005G036082E2AtanUp : Rat := ((50490963119 : Rat) / 549755813888)
def q11EdgeS005G036082E2AtanIndex : Nat := 0
theorem q11EdgeS005G036082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G036082E2AtanArgument = q11EdgeS005G036082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS005G036082E2AtanArgument = N3.frac (-1447716776357063500298071) (132961966958450000000000) := by simp only [q11EdgeS005G036082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (132961966958450000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-1447716776357063500298071 : Int) * 1 < (0 : Int) * 132961966958450000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G036082E2AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G036082E2AtanArgument) = N3.frac (1447716776357063500298071) (132961966958450000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-1447716776357063500298071) (132961966958450000000000))
  have hBridge8 : q11EdgeS005G036082E2AtanMagnitude = N3.frac (1447716776357063500298071) (132961966958450000000000) := by simp only [q11EdgeS005G036082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (132961966958450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (132961966958450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1447716776357063500298071 : Int) * 132961966958450000000000 = (1447716776357063500298071 : Int) * 132961966958450000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G036082E2AtanArgument) = q11EdgeS005G036082E2AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G036082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS005G036082E2AtanMagnitude = q11EdgeS005G036082E2AtanReduced := by
  have hBridge1 : q11EdgeS005G036082E2AtanMagnitude = N3.frac (1447716776357063500298071) (132961966958450000000000) := by simp only [q11EdgeS005G036082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (132961966958450000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 132961966958450000000000 < (1447716776357063500298071 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G036082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (132961966958450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1447716776357063500298071 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1447716776357063500298071 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 132961966958450000000000 * (1447716776357063500298071 : Int) = (132961966958450000000000 : Int) * 1 * (1447716776357063500298071 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G036082E2AtanMagnitude) = N3.frac (132961966958450000000000) (1447716776357063500298071) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G036082E2AtanReduced = N3.frac (132961966958450000000000) (1447716776357063500298071) := by simp only [q11EdgeS005G036082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (1447716776357063500298071 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1447716776357063500298071 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (132961966958450000000000 : Int) * 1447716776357063500298071 = (132961966958450000000000 : Int) * 1447716776357063500298071 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G036082E2AtanMagnitude) = q11EdgeS005G036082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G036082E2AtanIndex_exact : atIdx q11EdgeS005G036082E2AtanReduced = q11EdgeS005G036082E2AtanIndex := by
  have hBridge1 : q11EdgeS005G036082E2AtanReduced = N3.frac (132961966958450000000000) (1447716776357063500298071) := by simp only [q11EdgeS005G036082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1447716776357063500298071 : Int) := by decide +kernel
  have hInt11 : 0 < (8 : Int) := by decide +kernel
  have hInt12 : (132961966958450000000000 : Int) * 8 < (1 : Int) * 1447716776357063500298071 := by decide +kernel
  have hBridge13 : q11EdgeS005G036082E2AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS005G036082E2AtanIndex]
theorem q11EdgeS005G036082E2AtanRatio_exact : (q11EdgeS005G036082E2AtanReduced - (q11EdgeS005G036082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS005G036082E2AtanReduced * ((q11EdgeS005G036082E2AtanIndex : Rat) / 4)) = q11EdgeS005G036082E2AtanRatio := by
  have hBridge1 : q11EdgeS005G036082E2AtanReduced = N3.frac (132961966958450000000000) (1447716776357063500298071) := by simp only [q11EdgeS005G036082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS005G036082E2AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G036082E2AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS005G036082E2AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G036082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1447716776357063500298071 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1447716776357063500298071 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((132961966958450000000000 : Int) * 1 - (0 : Int) * 1447716776357063500298071) * (1447716776357063500298071 : Int) = (132961966958450000000000 : Int) * 1447716776357063500298071 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeS005G036082E2AtanReduced - ((q11EdgeS005G036082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (132961966958450000000000) (1447716776357063500298071) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1447716776357063500298071 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (132961966958450000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1447716776357063500298071 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeS005G036082E2AtanReduced * ((q11EdgeS005G036082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G036082E2AtanReduced * ((q11EdgeS005G036082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1447716776357063500298071 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1447716776357063500298071 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (132961966958450000000000 : Int) * 1 * (1447716776357063500298071 : Int) = (132961966958450000000000 : Int) * 1447716776357063500298071 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G036082E2AtanReduced - ((q11EdgeS005G036082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G036082E2AtanReduced * ((q11EdgeS005G036082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (132961966958450000000000) (1447716776357063500298071) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G036082E2AtanRatio = N3.frac (132961966958450000000000) (1447716776357063500298071) := by simp only [q11EdgeS005G036082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1447716776357063500298071 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1447716776357063500298071 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (132961966958450000000000 : Int) * 1447716776357063500298071 = (132961966958450000000000 : Int) * 1447716776357063500298071 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G036082E2AtanReduced - ((q11EdgeS005G036082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G036082E2AtanReduced * ((q11EdgeS005G036082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G036082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G036082E2AtanDown_exact : rdn q11EdgeS005G036082E2AtanRatio = q11EdgeS005G036082E2AtanDown := by
  have hBridge1 : q11EdgeS005G036082E2AtanRatio = N3.frac (132961966958450000000000) (1447716776357063500298071) := by simp only [q11EdgeS005G036082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1447716776357063500298071 : Nat) := by decide +kernel
  have hInt3 : (100981926237 : Int) * 1447716776357063500298071 ≤ (132961966958450000000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (132961966958450000000000 : Int) * 1099511627776 < ((100981926237 : Int)+1) * 1447716776357063500298071 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G036082E2AtanRatio) = N3.frac (100981926237) 1099511627776 := root129_rdn_cert (100981926237 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G036082E2AtanDown = N3.frac (100981926237) (1099511627776) := by simp only [q11EdgeS005G036082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (100981926237 : Int) * 1099511627776 = (100981926237 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G036082E2AtanRatio) = q11EdgeS005G036082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G036082E2AtanUp_exact : rup q11EdgeS005G036082E2AtanRatio = q11EdgeS005G036082E2AtanUp := by
  have hBridge1 : q11EdgeS005G036082E2AtanRatio = N3.frac (132961966958450000000000) (1447716776357063500298071) := by simp only [q11EdgeS005G036082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1447716776357063500298071 : Nat) := by decide +kernel
  have hInt3 : ((100981926238 : Int)-1) * 1447716776357063500298071 < (132961966958450000000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (132961966958450000000000 : Int) * 1099511627776 ≤ (100981926238 : Int) * 1447716776357063500298071 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G036082E2AtanRatio) = N3.frac (100981926238) 1099511627776 := root129_rup_cert (100981926238 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G036082E2AtanUp = N3.frac (50490963119) (549755813888) := by simp only [q11EdgeS005G036082E2AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (100981926238 : Int) * 549755813888 = (50490963119 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G036082E2AtanRatio) = q11EdgeS005G036082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G036082E2AtanH0 : Rat := ((991384984921238769371238450500392704941354169974964007494175868951323851134982358740781294583506898300838900199878722094757 : Rat) / (385 * 2 ^ 400))
def q11EdgeS005G036082E2AtanH1 : Rat := ((818217958183503439877455156405880631700889289181416215535452935826194703974461683054763954514596361 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS005G036082E2AtanH2 : Rat := ((135232875165310629437161300793954969435139704109521621970496332585835089557 : Rat) / (385 * 2 ^ 240))
def q11EdgeS005G036082E2AtanH3 : Rat := ((15971774400628383703127197584231989796231848360631 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G036082E2AtanH4 : Rat := ((13206407870922106740946415 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G036082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G036082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G036082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G036082E2AtanP1 : Rat := ((10197349426534908980169 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G036082E2AtanP2 : Rat := ((103985935326851837040063322683053439635268561 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G036082E2AtanP3 : Rat := ((1060380917972968713445141168398152224123605190083425095288938166809 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G036082E2AtanP4 : Rat := ((10813074745800212868989357513272151383043561435697812559585769229210755962828702595010721 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G036082E2AtanP5 : Rat := ((110264701558164907395033598819648767120803311717761239140818349034372908114059854420399523230734734597731391849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G036082E2AtanP6 : Rat := ((1124407691201195803097206160024061381681039527583378723852658196688583097688917697209239142765847026969324690533818607948945509242481 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G036082E2AtanH6_exact : hsum (-q11EdgeS005G036082E2AtanDown ^ 2) 6 0 = q11EdgeS005G036082E2AtanH6 := by
  have hBridge1 : q11EdgeS005G036082E2AtanDown = N3.frac (100981926237) (1099511627776) := by simp only [q11EdgeS005G036082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (100981926237 : Int) * (100981926237 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10197349426534908980169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G036082E2AtanDown * q11EdgeS005G036082E2AtanDown) = N3.frac (10197349426534908980169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082E2AtanDown ^ 2) = (q11EdgeS005G036082E2AtanDown * q11EdgeS005G036082E2AtanDown) := pow_two q11EdgeS005G036082E2AtanDown
  have hBridge8 : (q11EdgeS005G036082E2AtanDown ^ 2) = N3.frac (10197349426534908980169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082E2AtanDown ^ 2)) = N3.frac (-10197349426534908980169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10197349426534908980169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082E2AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G036082E2AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G036082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G036082E2AtanH5_exact : hsum (-q11EdgeS005G036082E2AtanDown ^ 2) 5 1 = q11EdgeS005G036082E2AtanH5 := by
  have hBridge1 : q11EdgeS005G036082E2AtanDown = N3.frac (100981926237) (1099511627776) := by simp only [q11EdgeS005G036082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (100981926237 : Int) * (100981926237 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10197349426534908980169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G036082E2AtanDown * q11EdgeS005G036082E2AtanDown) = N3.frac (10197349426534908980169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082E2AtanDown ^ 2) = (q11EdgeS005G036082E2AtanDown * q11EdgeS005G036082E2AtanDown) := pow_two q11EdgeS005G036082E2AtanDown
  have hBridge8 : (q11EdgeS005G036082E2AtanDown ^ 2) = N3.frac (10197349426534908980169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082E2AtanDown ^ 2)) = N3.frac (-10197349426534908980169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10197349426534908980169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082E2AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G036082E2AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G036082E2AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G036082E2AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-10197349426534908980169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G036082E2AtanDown ^ 2)) * q11EdgeS005G036082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G036082E2AtanDown ^ 2)) * q11EdgeS005G036082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G036082E2AtanDown ^ 2)) * q11EdgeS005G036082E2AtanH6)) = q11EdgeS005G036082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G036082E2AtanDown ^ 2) 5 0 q11EdgeS005G036082E2AtanH6 q11EdgeS005G036082E2AtanH5 q11EdgeS005G036082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_83ba8330b9c88691 : q11EdgeS005G036082E2AtanH4 = N3.frac (13206407870922106740946415) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G036082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082E2AtanH4_exact : hsum (-q11EdgeS005G036082E2AtanDown ^ 2) 4 2 = q11EdgeS005G036082E2AtanH4 := by
  have hBridge1 : q11EdgeS005G036082E2AtanDown = N3.frac (100981926237) (1099511627776) := by simp only [q11EdgeS005G036082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (100981926237 : Int) * (100981926237 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10197349426534908980169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G036082E2AtanDown * q11EdgeS005G036082E2AtanDown) = N3.frac (10197349426534908980169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082E2AtanDown ^ 2) = (q11EdgeS005G036082E2AtanDown * q11EdgeS005G036082E2AtanDown) := pow_two q11EdgeS005G036082E2AtanDown
  have hBridge8 : (q11EdgeS005G036082E2AtanDown ^ 2) = N3.frac (10197349426534908980169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082E2AtanDown ^ 2)) = N3.frac (-10197349426534908980169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10197349426534908980169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082E2AtanH4 = N3.frac (13206407870922106740946415) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_83ba8330b9c88691
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G036082E2AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G036082E2AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10197349426534908980169 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-10197349426534908980169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G036082E2AtanDown ^ 2)) * q11EdgeS005G036082E2AtanH5) = N3.frac (-10197349426534908980169) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-10197349426534908980169 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13206407870922106740946415 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G036082E2AtanDown ^ 2)) * q11EdgeS005G036082E2AtanH5)) = N3.frac (13206407870922106740946415) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13206407870922106740946415 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13206407870922106740946415 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G036082E2AtanDown ^ 2)) * q11EdgeS005G036082E2AtanH5)) = q11EdgeS005G036082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G036082E2AtanDown ^ 2) 4 1 q11EdgeS005G036082E2AtanH5 q11EdgeS005G036082E2AtanH4 q11EdgeS005G036082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1914942cd202d580 : q11EdgeS005G036082E2AtanH3 = N3.frac (15971774400628383703127197584231989796231848360631) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G036082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082E2AtanH3_exact : hsum (-q11EdgeS005G036082E2AtanDown ^ 2) 3 3 = q11EdgeS005G036082E2AtanH3 := by
  have hBridge1 : q11EdgeS005G036082E2AtanDown = N3.frac (100981926237) (1099511627776) := by simp only [q11EdgeS005G036082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (100981926237 : Int) * (100981926237 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10197349426534908980169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G036082E2AtanDown * q11EdgeS005G036082E2AtanDown) = N3.frac (10197349426534908980169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082E2AtanDown ^ 2) = (q11EdgeS005G036082E2AtanDown * q11EdgeS005G036082E2AtanDown) := pow_two q11EdgeS005G036082E2AtanDown
  have hBridge8 : (q11EdgeS005G036082E2AtanDown ^ 2) = N3.frac (10197349426534908980169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082E2AtanDown ^ 2)) = N3.frac (-10197349426534908980169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10197349426534908980169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082E2AtanH3 = N3.frac (15971774400628383703127197584231989796231848360631) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1914942cd202d580
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G036082E2AtanH4 = N3.frac (13206407870922106740946415) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_83ba8330b9c88691
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10197349426534908980169 : Int) * (13206407870922106740946415 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-14963372858792628159047939378160488569058516015 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G036082E2AtanDown ^ 2)) * q11EdgeS005G036082E2AtanH4) = N3.frac (-14963372858792628159047939378160488569058516015) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-14963372858792628159047939378160488569058516015 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15971774400628383703127197584231989796231848360631 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G036082E2AtanDown ^ 2)) * q11EdgeS005G036082E2AtanH4)) = N3.frac (15971774400628383703127197584231989796231848360631) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15971774400628383703127197584231989796231848360631 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15971774400628383703127197584231989796231848360631 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G036082E2AtanDown ^ 2)) * q11EdgeS005G036082E2AtanH4)) = q11EdgeS005G036082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G036082E2AtanDown ^ 2) 3 2 q11EdgeS005G036082E2AtanH4 q11EdgeS005G036082E2AtanH3 q11EdgeS005G036082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_119f563b72d21b8b : q11EdgeS005G036082E2AtanH2 = N3.frac (135232875165310629437161300793954969435139704109521621970496332585835089557) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G036082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082E2AtanH2_exact : hsum (-q11EdgeS005G036082E2AtanDown ^ 2) 2 4 = q11EdgeS005G036082E2AtanH2 := by
  have hBridge1 : q11EdgeS005G036082E2AtanDown = N3.frac (100981926237) (1099511627776) := by simp only [q11EdgeS005G036082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (100981926237 : Int) * (100981926237 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10197349426534908980169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G036082E2AtanDown * q11EdgeS005G036082E2AtanDown) = N3.frac (10197349426534908980169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082E2AtanDown ^ 2) = (q11EdgeS005G036082E2AtanDown * q11EdgeS005G036082E2AtanDown) := pow_two q11EdgeS005G036082E2AtanDown
  have hBridge8 : (q11EdgeS005G036082E2AtanDown ^ 2) = N3.frac (10197349426534908980169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082E2AtanDown ^ 2)) = N3.frac (-10197349426534908980169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10197349426534908980169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082E2AtanH2 = N3.frac (135232875165310629437161300793954969435139704109521621970496332585835089557) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_119f563b72d21b8b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G036082E2AtanH3 = N3.frac (15971774400628383703127197584231989796231848360631) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1914942cd202d580
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-10197349426534908980169 : Int) * (15971774400628383703127197584231989796231848360631 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-162869764524992788150521352649951256715311189980207560973468982739326639 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G036082E2AtanDown ^ 2)) * q11EdgeS005G036082E2AtanH3) = N3.frac (-162869764524992788150521352649951256715311189980207560973468982739326639) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-162869764524992788150521352649951256715311189980207560973468982739326639 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135232875165310629437161300793954969435139704109521621970496332585835089557 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G036082E2AtanDown ^ 2)) * q11EdgeS005G036082E2AtanH3)) = N3.frac (135232875165310629437161300793954969435139704109521621970496332585835089557) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135232875165310629437161300793954969435139704109521621970496332585835089557 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135232875165310629437161300793954969435139704109521621970496332585835089557 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G036082E2AtanDown ^ 2)) * q11EdgeS005G036082E2AtanH3)) = q11EdgeS005G036082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G036082E2AtanDown ^ 2) 2 3 q11EdgeS005G036082E2AtanH3 q11EdgeS005G036082E2AtanH2 q11EdgeS005G036082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f0915f88bcc1b903 : q11EdgeS005G036082E2AtanH1 = N3.frac (818217958183503439877455156405880631700889289181416215535452935826194703974461683054763954514596361) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G036082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082E2AtanH1_exact : hsum (-q11EdgeS005G036082E2AtanDown ^ 2) 1 5 = q11EdgeS005G036082E2AtanH1 := by
  have hBridge1 : q11EdgeS005G036082E2AtanDown = N3.frac (100981926237) (1099511627776) := by simp only [q11EdgeS005G036082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (100981926237 : Int) * (100981926237 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10197349426534908980169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G036082E2AtanDown * q11EdgeS005G036082E2AtanDown) = N3.frac (10197349426534908980169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082E2AtanDown ^ 2) = (q11EdgeS005G036082E2AtanDown * q11EdgeS005G036082E2AtanDown) := pow_two q11EdgeS005G036082E2AtanDown
  have hBridge8 : (q11EdgeS005G036082E2AtanDown ^ 2) = N3.frac (10197349426534908980169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082E2AtanDown ^ 2)) = N3.frac (-10197349426534908980169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10197349426534908980169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082E2AtanH1 = N3.frac (818217958183503439877455156405880631700889289181416215535452935826194703974461683054763954514596361) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f0915f88bcc1b903
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G036082E2AtanH2 = N3.frac (135232875165310629437161300793954969435139704109521621970496332585835089557) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_119f563b72d21b8b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-10197349426534908980169 : Int) * (135232875165310629437161300793954969435139704109521621970496332585835089557 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-1379016882015647281542733489798977473717317308631700298052694395119963483694976234692149651995133 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G036082E2AtanDown ^ 2)) * q11EdgeS005G036082E2AtanH2) = N3.frac (-1379016882015647281542733489798977473717317308631700298052694395119963483694976234692149651995133) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-1379016882015647281542733489798977473717317308631700298052694395119963483694976234692149651995133 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (818217958183503439877455156405880631700889289181416215535452935826194703974461683054763954514596361 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G036082E2AtanDown ^ 2)) * q11EdgeS005G036082E2AtanH2)) = N3.frac (818217958183503439877455156405880631700889289181416215535452935826194703974461683054763954514596361) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (818217958183503439877455156405880631700889289181416215535452935826194703974461683054763954514596361 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (818217958183503439877455156405880631700889289181416215535452935826194703974461683054763954514596361 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G036082E2AtanDown ^ 2)) * q11EdgeS005G036082E2AtanH2)) = q11EdgeS005G036082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G036082E2AtanDown ^ 2) 1 4 q11EdgeS005G036082E2AtanH2 q11EdgeS005G036082E2AtanH1 q11EdgeS005G036082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4ed390c3ce49f7aa : q11EdgeS005G036082E2AtanH0 = N3.frac (991384984921238769371238450500392704941354169974964007494175868951323851134982358740781294583506898300838900199878722094757) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G036082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082E2AtanH0_exact : hsum (-q11EdgeS005G036082E2AtanDown ^ 2) 0 6 = q11EdgeS005G036082E2AtanH0 := by
  have hBridge1 : q11EdgeS005G036082E2AtanDown = N3.frac (100981926237) (1099511627776) := by simp only [q11EdgeS005G036082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (100981926237 : Int) * (100981926237 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10197349426534908980169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G036082E2AtanDown * q11EdgeS005G036082E2AtanDown) = N3.frac (10197349426534908980169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082E2AtanDown ^ 2) = (q11EdgeS005G036082E2AtanDown * q11EdgeS005G036082E2AtanDown) := pow_two q11EdgeS005G036082E2AtanDown
  have hBridge8 : (q11EdgeS005G036082E2AtanDown ^ 2) = N3.frac (10197349426534908980169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082E2AtanDown ^ 2)) = N3.frac (-10197349426534908980169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10197349426534908980169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082E2AtanH0 = N3.frac (991384984921238769371238450500392704941354169974964007494175868951323851134982358740781294583506898300838900199878722094757) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4ed390c3ce49f7aa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G036082E2AtanH1 = N3.frac (818217958183503439877455156405880631700889289181416215535452935826194703974461683054763954514596361) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f0915f88bcc1b903
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-10197349426534908980169 : Int) * (818217958183503439877455156405880631700889289181416215535452935826194703974461683054763954514596361 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-2781218142221037646290430720766866675582560264287044945627983316825483341501501191632166429346166801983821009629062855003 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G036082E2AtanDown ^ 2)) * q11EdgeS005G036082E2AtanH1) = N3.frac (-2781218142221037646290430720766866675582560264287044945627983316825483341501501191632166429346166801983821009629062855003) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-2781218142221037646290430720766866675582560264287044945627983316825483341501501191632166429346166801983821009629062855003 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (991384984921238769371238450500392704941354169974964007494175868951323851134982358740781294583506898300838900199878722094757 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G036082E2AtanDown ^ 2)) * q11EdgeS005G036082E2AtanH1)) = N3.frac (991384984921238769371238450500392704941354169974964007494175868951323851134982358740781294583506898300838900199878722094757) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (991384984921238769371238450500392704941354169974964007494175868951323851134982358740781294583506898300838900199878722094757 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (991384984921238769371238450500392704941354169974964007494175868951323851134982358740781294583506898300838900199878722094757 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G036082E2AtanDown ^ 2)) * q11EdgeS005G036082E2AtanH1)) = q11EdgeS005G036082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G036082E2AtanDown ^ 2) 0 5 q11EdgeS005G036082E2AtanH1 q11EdgeS005G036082E2AtanH0 q11EdgeS005G036082E2AtanH1_exact hBridge33
theorem q11EdgeS005G036082E2AtanP0_exact : (q11EdgeS005G036082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G036082E2AtanP0 := by
  have hBridge1 : q11EdgeS005G036082E2AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G036082E2AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G036082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2c44f585898cb4bd : q11EdgeS005G036082E2AtanP1 = N3.frac (10197349426534908980169) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G036082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082E2AtanP1_exact : (q11EdgeS005G036082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G036082E2AtanP1 := by
  have hBridge1 : q11EdgeS005G036082E2AtanP1 = N3.frac (10197349426534908980169) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2c44f585898cb4bd
  have hBridge2 : q11EdgeS005G036082E2AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G036082E2AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082E2AtanDown = N3.frac (100981926237) (1099511627776) := by simp only [q11EdgeS005G036082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (100981926237 : Int) * (100981926237 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10197349426534908980169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G036082E2AtanDown * q11EdgeS005G036082E2AtanDown) = N3.frac (10197349426534908980169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082E2AtanDown ^ 2) = (q11EdgeS005G036082E2AtanDown * q11EdgeS005G036082E2AtanDown) := pow_two q11EdgeS005G036082E2AtanDown
  have hBridge10 : (q11EdgeS005G036082E2AtanDown ^ 2) = N3.frac (10197349426534908980169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (10197349426534908980169 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10197349426534908980169 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G036082E2AtanP0 * (q11EdgeS005G036082E2AtanDown ^ 2)) = N3.frac (10197349426534908980169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10197349426534908980169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (10197349426534908980169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082E2AtanP0 * (q11EdgeS005G036082E2AtanDown ^ 2)) = q11EdgeS005G036082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082E2AtanDown ^ 2) 0 q11EdgeS005G036082E2AtanP0 q11EdgeS005G036082E2AtanP1 q11EdgeS005G036082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_07f747108f545309 : q11EdgeS005G036082E2AtanP2 = N3.frac (103985935326851837040063322683053439635268561) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G036082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082E2AtanP2_exact : (q11EdgeS005G036082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G036082E2AtanP2 := by
  have hBridge1 : q11EdgeS005G036082E2AtanP2 = N3.frac (103985935326851837040063322683053439635268561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_07f747108f545309
  have hBridge2 : q11EdgeS005G036082E2AtanP1 = N3.frac (10197349426534908980169) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2c44f585898cb4bd
  have hBridge3 : q11EdgeS005G036082E2AtanDown = N3.frac (100981926237) (1099511627776) := by simp only [q11EdgeS005G036082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (100981926237 : Int) * (100981926237 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10197349426534908980169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G036082E2AtanDown * q11EdgeS005G036082E2AtanDown) = N3.frac (10197349426534908980169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082E2AtanDown ^ 2) = (q11EdgeS005G036082E2AtanDown * q11EdgeS005G036082E2AtanDown) := pow_two q11EdgeS005G036082E2AtanDown
  have hBridge10 : (q11EdgeS005G036082E2AtanDown ^ 2) = N3.frac (10197349426534908980169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10197349426534908980169 : Int) * (10197349426534908980169 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (103985935326851837040063322683053439635268561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G036082E2AtanP1 * (q11EdgeS005G036082E2AtanDown ^ 2)) = N3.frac (103985935326851837040063322683053439635268561) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (103985935326851837040063322683053439635268561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (103985935326851837040063322683053439635268561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082E2AtanP1 * (q11EdgeS005G036082E2AtanDown ^ 2)) = q11EdgeS005G036082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082E2AtanDown ^ 2) 1 q11EdgeS005G036082E2AtanP1 q11EdgeS005G036082E2AtanP2 q11EdgeS005G036082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8d59d2204f810074 : q11EdgeS005G036082E2AtanP3 = N3.frac (1060380917972968713445141168398152224123605190083425095288938166809) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G036082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082E2AtanP3_exact : (q11EdgeS005G036082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G036082E2AtanP3 := by
  have hBridge1 : q11EdgeS005G036082E2AtanP3 = N3.frac (1060380917972968713445141168398152224123605190083425095288938166809) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8d59d2204f810074
  have hBridge2 : q11EdgeS005G036082E2AtanP2 = N3.frac (103985935326851837040063322683053439635268561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_07f747108f545309
  have hBridge3 : q11EdgeS005G036082E2AtanDown = N3.frac (100981926237) (1099511627776) := by simp only [q11EdgeS005G036082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (100981926237 : Int) * (100981926237 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10197349426534908980169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G036082E2AtanDown * q11EdgeS005G036082E2AtanDown) = N3.frac (10197349426534908980169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082E2AtanDown ^ 2) = (q11EdgeS005G036082E2AtanDown * q11EdgeS005G036082E2AtanDown) := pow_two q11EdgeS005G036082E2AtanDown
  have hBridge10 : (q11EdgeS005G036082E2AtanDown ^ 2) = N3.frac (10197349426534908980169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (103985935326851837040063322683053439635268561 : Int) * (10197349426534908980169 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1060380917972968713445141168398152224123605190083425095288938166809 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G036082E2AtanP2 * (q11EdgeS005G036082E2AtanDown ^ 2)) = N3.frac (1060380917972968713445141168398152224123605190083425095288938166809) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1060380917972968713445141168398152224123605190083425095288938166809 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1060380917972968713445141168398152224123605190083425095288938166809 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082E2AtanP2 * (q11EdgeS005G036082E2AtanDown ^ 2)) = q11EdgeS005G036082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082E2AtanDown ^ 2) 2 q11EdgeS005G036082E2AtanP2 q11EdgeS005G036082E2AtanP3 q11EdgeS005G036082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_55b30860e48352da : q11EdgeS005G036082E2AtanP4 = N3.frac (10813074745800212868989357513272151383043561435697812559585769229210755962828702595010721) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G036082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082E2AtanP4_exact : (q11EdgeS005G036082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G036082E2AtanP4 := by
  have hBridge1 : q11EdgeS005G036082E2AtanP4 = N3.frac (10813074745800212868989357513272151383043561435697812559585769229210755962828702595010721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_55b30860e48352da
  have hBridge2 : q11EdgeS005G036082E2AtanP3 = N3.frac (1060380917972968713445141168398152224123605190083425095288938166809) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8d59d2204f810074
  have hBridge3 : q11EdgeS005G036082E2AtanDown = N3.frac (100981926237) (1099511627776) := by simp only [q11EdgeS005G036082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (100981926237 : Int) * (100981926237 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10197349426534908980169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G036082E2AtanDown * q11EdgeS005G036082E2AtanDown) = N3.frac (10197349426534908980169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082E2AtanDown ^ 2) = (q11EdgeS005G036082E2AtanDown * q11EdgeS005G036082E2AtanDown) := pow_two q11EdgeS005G036082E2AtanDown
  have hBridge10 : (q11EdgeS005G036082E2AtanDown ^ 2) = N3.frac (10197349426534908980169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1060380917972968713445141168398152224123605190083425095288938166809 : Int) * (10197349426534908980169 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (10813074745800212868989357513272151383043561435697812559585769229210755962828702595010721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G036082E2AtanP3 * (q11EdgeS005G036082E2AtanDown ^ 2)) = N3.frac (10813074745800212868989357513272151383043561435697812559585769229210755962828702595010721) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10813074745800212868989357513272151383043561435697812559585769229210755962828702595010721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (10813074745800212868989357513272151383043561435697812559585769229210755962828702595010721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082E2AtanP3 * (q11EdgeS005G036082E2AtanDown ^ 2)) = q11EdgeS005G036082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082E2AtanDown ^ 2) 3 q11EdgeS005G036082E2AtanP3 q11EdgeS005G036082E2AtanP4 q11EdgeS005G036082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ffdb661633c8f841 : q11EdgeS005G036082E2AtanP5 = N3.frac (110264701558164907395033598819648767120803311717761239140818349034372908114059854420399523230734734597731391849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G036082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082E2AtanP5_exact : (q11EdgeS005G036082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G036082E2AtanP5 := by
  have hBridge1 : q11EdgeS005G036082E2AtanP5 = N3.frac (110264701558164907395033598819648767120803311717761239140818349034372908114059854420399523230734734597731391849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ffdb661633c8f841
  have hBridge2 : q11EdgeS005G036082E2AtanP4 = N3.frac (10813074745800212868989357513272151383043561435697812559585769229210755962828702595010721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_55b30860e48352da
  have hBridge3 : q11EdgeS005G036082E2AtanDown = N3.frac (100981926237) (1099511627776) := by simp only [q11EdgeS005G036082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (100981926237 : Int) * (100981926237 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10197349426534908980169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G036082E2AtanDown * q11EdgeS005G036082E2AtanDown) = N3.frac (10197349426534908980169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082E2AtanDown ^ 2) = (q11EdgeS005G036082E2AtanDown * q11EdgeS005G036082E2AtanDown) := pow_two q11EdgeS005G036082E2AtanDown
  have hBridge10 : (q11EdgeS005G036082E2AtanDown ^ 2) = N3.frac (10197349426534908980169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10813074745800212868989357513272151383043561435697812559585769229210755962828702595010721 : Int) * (10197349426534908980169 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (110264701558164907395033598819648767120803311717761239140818349034372908114059854420399523230734734597731391849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G036082E2AtanP4 * (q11EdgeS005G036082E2AtanDown ^ 2)) = N3.frac (110264701558164907395033598819648767120803311717761239140818349034372908114059854420399523230734734597731391849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (110264701558164907395033598819648767120803311717761239140818349034372908114059854420399523230734734597731391849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (110264701558164907395033598819648767120803311717761239140818349034372908114059854420399523230734734597731391849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082E2AtanP4 * (q11EdgeS005G036082E2AtanDown ^ 2)) = q11EdgeS005G036082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082E2AtanDown ^ 2) 4 q11EdgeS005G036082E2AtanP4 q11EdgeS005G036082E2AtanP5 q11EdgeS005G036082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2604aab66f13fd78 : q11EdgeS005G036082E2AtanP6 = N3.frac (1124407691201195803097206160024061381681039527583378723852658196688583097688917697209239142765847026969324690533818607948945509242481) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G036082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082E2AtanP6_exact : (q11EdgeS005G036082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G036082E2AtanP6 := by
  have hBridge1 : q11EdgeS005G036082E2AtanP6 = N3.frac (1124407691201195803097206160024061381681039527583378723852658196688583097688917697209239142765847026969324690533818607948945509242481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2604aab66f13fd78
  have hBridge2 : q11EdgeS005G036082E2AtanP5 = N3.frac (110264701558164907395033598819648767120803311717761239140818349034372908114059854420399523230734734597731391849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ffdb661633c8f841
  have hBridge3 : q11EdgeS005G036082E2AtanDown = N3.frac (100981926237) (1099511627776) := by simp only [q11EdgeS005G036082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (100981926237 : Int) * (100981926237 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10197349426534908980169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G036082E2AtanDown * q11EdgeS005G036082E2AtanDown) = N3.frac (10197349426534908980169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082E2AtanDown ^ 2) = (q11EdgeS005G036082E2AtanDown * q11EdgeS005G036082E2AtanDown) := pow_two q11EdgeS005G036082E2AtanDown
  have hBridge10 : (q11EdgeS005G036082E2AtanDown ^ 2) = N3.frac (10197349426534908980169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (110264701558164907395033598819648767120803311717761239140818349034372908114059854420399523230734734597731391849 : Int) * (10197349426534908980169 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1124407691201195803097206160024061381681039527583378723852658196688583097688917697209239142765847026969324690533818607948945509242481 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G036082E2AtanP5 * (q11EdgeS005G036082E2AtanDown ^ 2)) = N3.frac (1124407691201195803097206160024061381681039527583378723852658196688583097688917697209239142765847026969324690533818607948945509242481) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1124407691201195803097206160024061381681039527583378723852658196688583097688917697209239142765847026969324690533818607948945509242481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1124407691201195803097206160024061381681039527583378723852658196688583097688917697209239142765847026969324690533818607948945509242481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082E2AtanP5 * (q11EdgeS005G036082E2AtanDown ^ 2)) = q11EdgeS005G036082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082E2AtanDown ^ 2) 5 q11EdgeS005G036082E2AtanP5 q11EdgeS005G036082E2AtanP6 q11EdgeS005G036082E2AtanP5_exact hBridge19
def q11EdgeS005G036082E2AtanSeries : QI := ⟨((1573363218028455212897536775293315660968129954649475685129308752911534125959126794584176891101535612622711854772064051874539197574200151647156348622213266680947 : Rat) / (5005 * 2 ^ 520)), ((1573363218044166993929858876275336763260660847483881776611556581200996886270357052687713585814333144080204280972731972078383953192364684362133904086099681989517 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS005G036082E2AtanShifted : QI := ⟨((1573363218028455212897536775293315660968129954649475685129308752911534125959126794584176891101535612622711854772064051874539197574200151647156348622213266680947 : Rat) / (5005 * 2 ^ 520)), ((1573363218044166993929858876275336763260660847483881776611556581200996886270357052687713585814333144080204280972731972078383953192364684362133904086099681989517 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS005G036082E2AtanPositive : QI := ⟨((484687655470581981538273759699604987365693880283906517525001914085646078478983908179956634584690883420314996223917347197082412549268422142615397371265801957016702083864312423 : Rat) / (95462799072265625 * 2 ^ 520)), ((484687655470881659980622580990658861502642311805949975016177215398712672969917869707525371687105218724759804300860637341487742744017308955801414299723689030805818610067326361 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS005G036082E2AtanValue : QI := ⟨((-203301175095 : Rat) / 137438953472), ((-813204700379 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_57b9cfaae0b78455 : q11EdgeS005G036082E2AtanSeries.lo = N3.frac (1573363218028455212897536775293315660968129954649475685129308752911534125959126794584176891101535612622711854772064051874539197574200151647156348622213266680947) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G036082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d95dc737d153152d : q11EdgeS005G036082E2AtanSeries.hi = N3.frac (1573363218044166993929858876275336763260660847483881776611556581200996886270357052687713585814333144080204280972731972078383953192364684362133904086099681989517) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G036082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082E2AtanSeries_exact : atser q11EdgeS005G036082E2AtanRatio = q11EdgeS005G036082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G036082E2AtanRatio q11EdgeS005G036082E2AtanDown q11EdgeS005G036082E2AtanUp q11EdgeS005G036082E2AtanH0 q11EdgeS005G036082E2AtanP6 q11EdgeS005G036082E2AtanSeries
    q11EdgeS005G036082E2AtanDown_exact q11EdgeS005G036082E2AtanUp_exact q11EdgeS005G036082E2AtanH0_exact q11EdgeS005G036082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082E2AtanDown = N3.frac (100981926237) (1099511627776) := by simp only [q11EdgeS005G036082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G036082E2AtanUp = N3.frac (50490963119) (549755813888) := by simp only [q11EdgeS005G036082E2AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G036082E2AtanH0 = N3.frac (991384984921238769371238450500392704941354169974964007494175868951323851134982358740781294583506898300838900199878722094757) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4ed390c3ce49f7aa
  have hBridge7 : q11EdgeS005G036082E2AtanP6 = N3.frac (1124407691201195803097206160024061381681039527583378723852658196688583097688917697209239142765847026969324690533818607948945509242481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2604aab66f13fd78
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (100981926237 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G036082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (100981926237 : Int) * (991384984921238769371238450500392704941354169974964007494175868951323851134982358740781294583506898300838900199878722094757 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (100111965419785890663311056077768831869920732203304175541506782805547963678811557280657848893381061240995974455204357670918573498439409 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G036082E2AtanDown * q11EdgeS005G036082E2AtanH0) = N3.frac (100111965419785890663311056077768831869920732203304175541506782805547963678811557280657848893381061240995974455204357670918573498439409) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (100981926237 : Int) * (1124407691201195803097206160024061381681039527583378723852658196688583097688917697209239142765847026969324690533818607948945509242481 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (113544854533194628514556048592331784590075036635906077159324322474379936030867252071947287869673876640242095561188922821838437276256618088873997 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G036082E2AtanDown * q11EdgeS005G036082E2AtanP6) = N3.frac (113544854533194628514556048592331784590075036635906077159324322474379936030867252071947287869673876640242095561188922821838437276256618088873997) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (113544854533194628514556048592331784590075036635906077159324322474379936030867252071947287869673876640242095561188922821838437276256618088873997 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (113544854533194628514556048592331784590075036635906077159324322474379936030867252071947287869673876640242095561188922821838437276256618088873997 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G036082E2AtanDown * q11EdgeS005G036082E2AtanP6) / (13 : Rat)) = N3.frac (113544854533194628514556048592331784590075036635906077159324322474379936030867252071947287869673876640242095561188922821838437276256618088873997) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((100111965419785890663311056077768831869920732203304175541506782805547963678811557280657848893381061240995974455204357670918573498439409 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (113544854533194628514556048592331784590075036635906077159324322474379936030867252071947287869673876640242095561188922821838437276256618088873997 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1573363218028455212897536775293315660968129954649475685129308752911534125959126794584176891101535612622711854772064051874539197574200151647156348622213266680947 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G036082E2AtanDown * q11EdgeS005G036082E2AtanH0) - ((q11EdgeS005G036082E2AtanDown * q11EdgeS005G036082E2AtanP6) / (13 : Rat))) = N3.frac (1573363218028455212897536775293315660968129954649475685129308752911534125959126794584176891101535612622711854772064051874539197574200151647156348622213266680947) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((100111965419785890663311056077768831869920732203304175541506782805547963678811557280657848893381061240995974455204357670918573498439409 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (113544854533194628514556048592331784590075036635906077159324322474379936030867252071947287869673876640242095561188922821838437276256618088873997 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1573363218028542642435527335157271869125546050123610042907518400590946805687432067134920658885631012034371503657077038288121313044772967243859066218141699658637 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G036082E2AtanDown * q11EdgeS005G036082E2AtanH0) + ((q11EdgeS005G036082E2AtanDown * q11EdgeS005G036082E2AtanP6) / (13 : Rat))) = N3.frac (1573363218028542642435527335157271869125546050123610042907518400590946805687432067134920658885631012034371503657077038288121313044772967243859066218141699658637) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((50490963119 : Int) * 1099511627776 - (100981926237 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G036082E2AtanUp - q11EdgeS005G036082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1573363218028542642435527335157271869125546050123610042907518400590946805687432067134920658885631012034371503657077038288121313044772967243859066218141699658637 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1573363218044166993929858876275336763260660847483881776611556581200996886270357052687713585814333144080204280972731972078383953192364684362133904086099681989517 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G036082E2AtanDown * q11EdgeS005G036082E2AtanH0) + ((q11EdgeS005G036082E2AtanDown * q11EdgeS005G036082E2AtanP6) / (13 : Rat))) + (q11EdgeS005G036082E2AtanUp - q11EdgeS005G036082E2AtanDown)) = N3.frac (1573363218044166993929858876275336763260660847483881776611556581200996886270357052687713585814333144080204280972731972078383953192364684362133904086099681989517) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G036082E2AtanSeries.lo = N3.frac (1573363218028455212897536775293315660968129954649475685129308752911534125959126794584176891101535612622711854772064051874539197574200151647156348622213266680947) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_57b9cfaae0b78455
  have hBridge52 : q11EdgeS005G036082E2AtanSeries.hi = N3.frac (1573363218044166993929858876275336763260660847483881776611556581200996886270357052687713585814333144080204280972731972078383953192364684362133904086099681989517) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d95dc737d153152d
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1573363218028455212897536775293315660968129954649475685129308752911534125959126794584176891101535612622711854772064051874539197574200151647156348622213266680947 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1573363218028455212897536775293315660968129954649475685129308752911534125959126794584176891101535612622711854772064051874539197574200151647156348622213266680947 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G036082E2AtanDown * q11EdgeS005G036082E2AtanH0) - ((q11EdgeS005G036082E2AtanDown * q11EdgeS005G036082E2AtanP6) / (13 : Rat))) = q11EdgeS005G036082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1573363218044166993929858876275336763260660847483881776611556581200996886270357052687713585814333144080204280972731972078383953192364684362133904086099681989517 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1573363218044166993929858876275336763260660847483881776611556581200996886270357052687713585814333144080204280972731972078383953192364684362133904086099681989517 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G036082E2AtanDown * q11EdgeS005G036082E2AtanH0) + ((q11EdgeS005G036082E2AtanDown * q11EdgeS005G036082E2AtanP6) / (13 : Rat))) + (q11EdgeS005G036082E2AtanUp - q11EdgeS005G036082E2AtanDown)) = q11EdgeS005G036082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_605e1c2a3b78c43e : q11EdgeS005G036082E2AtanShifted.lo = N3.frac (1573363218028455212897536775293315660968129954649475685129308752911534125959126794584176891101535612622711854772064051874539197574200151647156348622213266680947) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G036082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f7fc24acd8935965 : q11EdgeS005G036082E2AtanShifted.hi = N3.frac (1573363218044166993929858876275336763260660847483881776611556581200996886270357052687713585814333144080204280972731972078383953192364684362133904086099681989517) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G036082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082E2AtanShifted_exact : atanS q11EdgeS005G036082E2AtanReduced = q11EdgeS005G036082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G036082E2AtanReduced q11EdgeS005G036082E2AtanRatio q11EdgeS005G036082E2AtanIndex q11EdgeS005G036082E2AtanSeries q11EdgeS005G036082E2AtanShifted
    q11EdgeS005G036082E2AtanIndex_exact q11EdgeS005G036082E2AtanRatio_exact q11EdgeS005G036082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082E2AtanSeries.lo = N3.frac (1573363218028455212897536775293315660968129954649475685129308752911534125959126794584176891101535612622711854772064051874539197574200151647156348622213266680947) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_57b9cfaae0b78455
  have hBridge5 : q11EdgeS005G036082E2AtanSeries.hi = N3.frac (1573363218044166993929858876275336763260660847483881776611556581200996886270357052687713585814333144080204280972731972078383953192364684362133904086099681989517) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d95dc737d153152d
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1573363218028455212897536775293315660968129954649475685129308752911534125959126794584176891101535612622711854772064051874539197574200151647156348622213266680947 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1573363218028455212897536775293315660968129954649475685129308752911534125959126794584176891101535612622711854772064051874539197574200151647156348622213266680947 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS005G036082E2AtanSeries.lo) = N3.frac (1573363218028455212897536775293315660968129954649475685129308752911534125959126794584176891101535612622711854772064051874539197574200151647156348622213266680947) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1573363218044166993929858876275336763260660847483881776611556581200996886270357052687713585814333144080204280972731972078383953192364684362133904086099681989517 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1573363218044166993929858876275336763260660847483881776611556581200996886270357052687713585814333144080204280972731972078383953192364684362133904086099681989517 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS005G036082E2AtanSeries.hi) = N3.frac (1573363218044166993929858876275336763260660847483881776611556581200996886270357052687713585814333144080204280972731972078383953192364684362133904086099681989517) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS005G036082E2AtanShifted.lo = N3.frac (1573363218028455212897536775293315660968129954649475685129308752911534125959126794584176891101535612622711854772064051874539197574200151647156348622213266680947) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_605e1c2a3b78c43e
  have hBridge17 : q11EdgeS005G036082E2AtanShifted.hi = N3.frac (1573363218044166993929858876275336763260660847483881776611556581200996886270357052687713585814333144080204280972731972078383953192364684362133904086099681989517) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f7fc24acd8935965
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (1573363218028455212897536775293315660968129954649475685129308752911534125959126794584176891101535612622711854772064051874539197574200151647156348622213266680947 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1573363218028455212897536775293315660968129954649475685129308752911534125959126794584176891101535612622711854772064051874539197574200151647156348622213266680947 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS005G036082E2AtanSeries.lo) = q11EdgeS005G036082E2AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (1573363218044166993929858876275336763260660847483881776611556581200996886270357052687713585814333144080204280972731972078383953192364684362133904086099681989517 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1573363218044166993929858876275336763260660847483881776611556581200996886270357052687713585814333144080204280972731972078383953192364684362133904086099681989517 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS005G036082E2AtanSeries.hi) = q11EdgeS005G036082E2AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS005G036082E2AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_7467a8244f0553c6 : q11EdgeS005G036082E2AtanPositive.lo = N3.frac (484687655470581981538273759699604987365693880283906517525001914085646078478983908179956634584690883420314996223917347197082412549268422142615397371265801957016702083864312423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G036082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5ba89e4b86547a3f : q11EdgeS005G036082E2AtanPositive.hi = N3.frac (484687655470881659980622580990658861502642311805949975016177215398712672969917869707525371687105218724759804300860637341487742744017308955801414299723689030805818610067326361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G036082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082E2AtanPositive_exact : atanP q11EdgeS005G036082E2AtanMagnitude = q11EdgeS005G036082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G036082E2AtanMagnitude q11EdgeS005G036082E2AtanReduced q11EdgeS005G036082E2AtanShifted q11EdgeS005G036082E2AtanPositive
    q11EdgeS005G036082E2AtanReduced_exact q11EdgeS005G036082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082E2AtanMagnitude = N3.frac (1447716776357063500298071) (132961966958450000000000) := by simp only [q11EdgeS005G036082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (132961966958450000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 132961966958450000000000 < (1447716776357063500298071 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G036082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G036082E2AtanShifted.lo = N3.frac (1573363218028455212897536775293315660968129954649475685129308752911534125959126794584176891101535612622711854772064051874539197574200151647156348622213266680947) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_605e1c2a3b78c43e
  have hBridge24 : q11EdgeS005G036082E2AtanShifted.hi = N3.frac (1573363218044166993929858876275336763260660847483881776611556581200996886270357052687713585814333144080204280972731972078383953192364684362133904086099681989517) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f7fc24acd8935965
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1573363218044166993929858876275336763260660847483881776611556581200996886270357052687713585814333144080204280972731972078383953192364684362133904086099681989517 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (484687655470581981538273759699604987365693880283906517525001914085646078478983908179956634584690883420314996223917347197082412549268422142615397371265801957016702083864312423 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G036082E2AtanShifted.hi) = N3.frac (484687655470581981538273759699604987365693880283906517525001914085646078478983908179956634584690883420314996223917347197082412549268422142615397371265801957016702083864312423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1573363218028455212897536775293315660968129954649475685129308752911534125959126794584176891101535612622711854772064051874539197574200151647156348622213266680947 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (484687655470881659980622580990658861502642311805949975016177215398712672969917869707525371687105218724759804300860637341487742744017308955801414299723689030805818610067326361 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G036082E2AtanShifted.lo) = N3.frac (484687655470881659980622580990658861502642311805949975016177215398712672969917869707525371687105218724759804300860637341487742744017308955801414299723689030805818610067326361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G036082E2AtanPositive.lo = N3.frac (484687655470581981538273759699604987365693880283906517525001914085646078478983908179956634584690883420314996223917347197082412549268422142615397371265801957016702083864312423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7467a8244f0553c6
  have hBridge46 : q11EdgeS005G036082E2AtanPositive.hi = N3.frac (484687655470881659980622580990658861502642311805949975016177215398712672969917869707525371687105218724759804300860637341487742744017308955801414299723689030805818610067326361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5ba89e4b86547a3f
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (484687655470581981538273759699604987365693880283906517525001914085646078478983908179956634584690883420314996223917347197082412549268422142615397371265801957016702083864312423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (484687655470581981538273759699604987365693880283906517525001914085646078478983908179956634584690883420314996223917347197082412549268422142615397371265801957016702083864312423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G036082E2AtanShifted.hi) = q11EdgeS005G036082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (484687655470881659980622580990658861502642311805949975016177215398712672969917869707525371687105218724759804300860637341487742744017308955801414299723689030805818610067326361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (484687655470881659980622580990658861502642311805949975016177215398712672969917869707525371687105218724759804300860637341487742744017308955801414299723689030805818610067326361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G036082E2AtanShifted.lo) = q11EdgeS005G036082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G036082E2AtanValue_exact : atanI q11EdgeS005G036082E2AtanArgument = q11EdgeS005G036082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G036082E2AtanArgument q11EdgeS005G036082E2AtanMagnitude q11EdgeS005G036082E2AtanPositive q11EdgeS005G036082E2AtanValue
    q11EdgeS005G036082E2AtanMagnitude_exact q11EdgeS005G036082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082E2AtanArgument = N3.frac (-1447716776357063500298071) (132961966958450000000000) := by simp only [q11EdgeS005G036082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (132961966958450000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-1447716776357063500298071 : Int) * 1 < (0 : Int) * 132961966958450000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G036082E2AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G036082E2AtanPositive.lo = N3.frac (484687655470581981538273759699604987365693880283906517525001914085646078478983908179956634584690883420314996223917347197082412549268422142615397371265801957016702083864312423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7467a8244f0553c6
  have hBridge10 : q11EdgeS005G036082E2AtanPositive.hi = N3.frac (484687655470881659980622580990658861502642311805949975016177215398712672969917869707525371687105218724759804300860637341487742744017308955801414299723689030805818610067326361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5ba89e4b86547a3f
  have hBridge11 : (-q11EdgeS005G036082E2AtanPositive.hi) = N3.frac (-484687655470881659980622580990658861502642311805949975016177215398712672969917869707525371687105218724759804300860637341487742744017308955801414299723689030805818610067326361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (484687655470881659980622580990658861502642311805949975016177215398712672969917869707525371687105218724759804300860637341487742744017308955801414299723689030805818610067326361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt13 : (-1626409400760 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (-484687655470881659980622580990658861502642311805949975016177215398712672969917869707525371687105218724759804300860637341487742744017308955801414299723689030805818610067326361 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 159634199562885935227799718144707283160766203015741912251582431245036382427453704652783461737177390085809685885511872183605165393745964440863291693867147072680171864655396864 rfl
  have hInt14 : (-484687655470881659980622580990658861502642311805949975016177215398712672969917869707525371687105218724759804300860637341487742744017308955801414299723689030805818610067326361 : Int) * 1099511627776 < ((-1626409400760 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 168032200287517865960520570507735391976119665793168873175695034701386610592654218291031874504645616044994071195656890924417481986497163403774893917829390527319828135344603135 rfl
  have hBridge15 : (rdn (-q11EdgeS005G036082E2AtanPositive.hi)) = N3.frac (-1626409400760) 1099511627776 := root129_rdn_cert (-1626409400760 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G036082E2AtanPositive.lo) = N3.frac (-484687655470581981538273759699604987365693880283906517525001914085646078478983908179956634584690883420314996223917347197082412549268422142615397371265801957016702083864312423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (484687655470581981538273759699604987365693880283906517525001914085646078478983908179956634584690883420314996223917347197082412549268422142615397371265801957016702083864312423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((-1626409400758 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (-484687655470581981538273759699604987365693880283906517525001914085646078478983908179956634584690883420314996223917347197082412549268422142615397371265801957016702083864312423 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 161467731668810804561050448319461696195951506140047828921426452314327503104607412913159555682529840586835129920505811034694145543641530286848260049631545351098583472251338751 rfl
  have hInt19 : (-484687655470581981538273759699604987365693880283906517525001914085646078478983908179956634584690883420314996223917347197082412549268422142615397371265801957016702083864312423 : Int) * 1099511627776 ≤ (-1626409400758 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 166198668181592996627269840332980978940934362668862956505851013632095489915500510030655780559293165543968627160662952073328501836601597557789925562064992248901416527748661248 rfl
  have hBridge20 : (rup (-q11EdgeS005G036082E2AtanPositive.lo)) = N3.frac (-1626409400758) 1099511627776 := root129_rup_cert (-1626409400758 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G036082E2AtanValue.lo = N3.frac (-203301175095) (137438953472) := by simp only [q11EdgeS005G036082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G036082E2AtanValue.hi = N3.frac (-813204700379) (549755813888) := by simp only [q11EdgeS005G036082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1626409400760 : Int) * 137438953472 = (-203301175095 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G036082E2AtanPositive.hi)) = q11EdgeS005G036082E2AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1626409400758 : Int) * 549755813888 = (-813204700379 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G036082E2AtanPositive.lo)) = q11EdgeS005G036082E2AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G036082E2 : EV := ⟨⟨((241790315691 : Rat) / 1099511627776), ((120895157847 : Rat) / 549755813888)⟩, ⟨((1673390037379 : Rat) / 2199023255552), ((1673390037381 : Rat) / 2199023255552)⟩, ⟨((-203301175095 : Rat) / 137438953472), ((-813204700379 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G036082E2AtU_exact : edge q11EdgeS005G036082E2U q11EdgeS005G036082Y = q11EdgeS005G036082E2 := by
  refine q11Edge082_exact q11EdgeS005G036082E2U q11EdgeS005G036082Y q11EdgeS005G036082E2LogArgument q11EdgeS005G036082E2AtanArgument q11EdgeS005G036082E2LogValue q11EdgeS005G036082E2AtanValue q11EdgeS005G036082E2
    q11EdgeS005G036082E2LogArgument_exact q11EdgeS005G036082E2AtanArgument_exact q11EdgeS005G036082E2LogValue_exact q11EdgeS005G036082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082E2U = N3.frac (-1447716776357063500298071) (679239036534770486605000) := by simp only [q11EdgeS005G036082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-1447716776357063500298071 : Int) * 1 < (0 : Int) * 679239036534770486605000 := by decide +kernel
  have hBridge19 : q11EdgeS005G036082E2U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (135847807306954097321 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 135847807306954097321 ≤ (26592393391690000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G036082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G036082E2LogValue.lo = N3.frac (1673390037379) (1099511627776) := by simp only [q11EdgeS005G036082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G036082E2LogValue.hi = N3.frac (1673390037381) (1099511627776) := by simp only [q11EdgeS005G036082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (1673390037379 : Int) * (2199023255552 : Int) = (1673390037379 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082E2LogValue.lo) = N3.frac (1673390037379) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (1673390037381 : Int) * (2199023255552 : Int) = (1673390037381 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082E2LogValue.hi) = N3.frac (1673390037381) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G036082E2AtanValue.lo = N3.frac (-203301175095) (137438953472) := by simp only [q11EdgeS005G036082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G036082E2AtanValue.hi = N3.frac (-813204700379) (549755813888) := by simp only [q11EdgeS005G036082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((1673390037381 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-525633218171 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082E2LogValue.hi) - (1 : Rat)) = N3.frac (-525633218171) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1493662437418694864299254307880960000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-1447716776357063500298071 : Int) * (-525633218171 : Int) * (1493662437418694864299254307880960000 : Int) = (760968028156709173449076877473448141 : Int) * 679239036534770486605000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G036082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082E2LogValue.hi) - (1 : Rat))) = N3.frac (760968028156709173449076877473448141) (1493662437418694864299254307880960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (145865472404169420341724053504 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (26592393391690000000 : Int) * (-203301175095 : Int) * (145865472404169420341724053504 : Int) = (-42236443946242887562191796875 : Int) * 135847807306954097321 * 137438953472 := by decide +kernel
  have hBridge52 : (q11EdgeS005G036082Y * q11EdgeS005G036082E2AtanValue.lo) = N3.frac (-42236443946242887562191796875) (145865472404169420341724053504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1493662437418694864299254307880960000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (145865472404169420341724053504 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (1493662437418694864299254307880960000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((760968028156709173449076877473448141 : Int) * 145865472404169420341724053504 + (-42236443946242887562191796875 : Int) * 1493662437418694864299254307880960000) * (1493662437418694864299254307880960000 : Int) = (328466842147182004812232877473448141 : Int) * 1493662437418694864299254307880960000 * 145865472404169420341724053504 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G036082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G036082Y * q11EdgeS005G036082E2AtanValue.lo)) = N3.frac (328466842147182004812232877473448141) (1493662437418694864299254307880960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((1673390037379 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-525633218173 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082E2LogValue.lo) - (1 : Rat)) = N3.frac (-525633218173) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (1493662437418694864299254307880960000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-1447716776357063500298071 : Int) * (-525633218173 : Int) * (1493662437418694864299254307880960000 : Int) = (760968028159604607001791004474044283 : Int) * 679239036534770486605000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G036082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082E2LogValue.lo) - (1 : Rat))) = N3.frac (760968028159604607001791004474044283) (1493662437418694864299254307880960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (583461889616677681366896214016 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (26592393391690000000 : Int) * (-813204700379 : Int) * (583461889616677681366896214016 : Int) = (-168945775784763797175394609375 : Int) * 135847807306954097321 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G036082Y * q11EdgeS005G036082E2AtanValue.hi) = N3.frac (-168945775784763797175394609375) (583461889616677681366896214016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1493662437418694864299254307880960000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (583461889616677681366896214016 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1493662437418694864299254307880960000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((760968028159604607001791004474044283 : Int) * 583461889616677681366896214016 + (-168945775784763797175394609375 : Int) * 1493662437418694864299254307880960000) * (1493662437418694864299254307880960000 : Int) = (328466842150609286232780804474044283 : Int) * 1493662437418694864299254307880960000 * 583461889616677681366896214016 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G036082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G036082Y * q11EdgeS005G036082E2AtanValue.hi)) = N3.frac (328466842150609286232780804474044283) (1493662437418694864299254307880960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1493662437418694864299254307880960000 : Nat) := by decide +kernel
  have hInt79 : (241790315691 : Int) * 1493662437418694864299254307880960000 ≤ (328466842147182004812232877473448141 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (328466842147182004812232877473448141 : Int) * 1099511627776 < ((241790315691 : Int)+1) * 1493662437418694864299254307880960000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G036082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G036082Y * q11EdgeS005G036082E2AtanValue.lo))) = N3.frac (241790315691) 1099511627776 := root129_rdn_cert (241790315691 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1493662437418694864299254307880960000 : Nat) := by decide +kernel
  have hInt83 : ((241790315694 : Int)-1) * 1493662437418694864299254307880960000 < (328466842150609286232780804474044283 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (328466842150609286232780804474044283 : Int) * 1099511627776 ≤ (241790315694 : Int) * 1493662437418694864299254307880960000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G036082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G036082Y * q11EdgeS005G036082E2AtanValue.hi))) = N3.frac (241790315694) 1099511627776 := root129_rup_cert (241790315694 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G036082E2.g.lo = N3.frac (241790315691) (1099511627776) := by simp only [q11EdgeS005G036082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (241790315691 : Int) * 1099511627776 = (241790315691 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G036082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G036082Y * q11EdgeS005G036082E2AtanValue.lo))) = q11EdgeS005G036082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G036082E2.g.hi = N3.frac (120895157847) (549755813888) := by simp only [q11EdgeS005G036082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (241790315694 : Int) * 549755813888 = (120895157847 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G036082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G036082Y * q11EdgeS005G036082E2AtanValue.hi))) = q11EdgeS005G036082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G036082E2.l.lo = N3.frac (1673390037379) (2199023255552) := by simp only [q11EdgeS005G036082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1673390037379 : Int) * 2199023255552 = (1673390037379 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082E2LogValue.lo) = q11EdgeS005G036082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G036082E2.l.hi = N3.frac (1673390037381) (2199023255552) := by simp only [q11EdgeS005G036082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1673390037381 : Int) * 2199023255552 = (1673390037381 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082E2LogValue.hi) = q11EdgeS005G036082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G036082E2.a.lo = N3.frac (-203301175095) (137438953472) := by simp only [q11EdgeS005G036082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-203301175095 : Int) * 137438953472 = (-203301175095 : Int) * 137438953472 := by decide +kernel
  have hBridge110 : q11EdgeS005G036082E2AtanValue.lo = q11EdgeS005G036082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G036082E2.a.hi = N3.frac (-813204700379) (549755813888) := by simp only [q11EdgeS005G036082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-813204700379 : Int) * 549755813888 = (-813204700379 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G036082E2AtanValue.hi = q11EdgeS005G036082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G036082E2_exact : edge (q11EdgeS005G036082X - 2) q11EdgeS005G036082Y = q11EdgeS005G036082E2 := by
  rw [q11EdgeS005G036082E2U_exact]
  exact q11EdgeS005G036082E2AtU_exact

end Li2Lean.P0.Q11Data
end
