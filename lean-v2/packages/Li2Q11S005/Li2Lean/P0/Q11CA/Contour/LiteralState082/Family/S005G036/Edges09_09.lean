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

def q11EdgeS005G036082F00U : Rat := ((250380814979862716214429 : Rat) / 679239036534770486605000)
def q11EdgeS005G036082F00LogArgument : Rat := ((80369437167440195492196808257530620704307796041 : Rat) / 461365668752683275891641698903748484426025000000)
def q11EdgeS005G036082F00AtanArgument : Rat := ((35768687854266102316347 : Rat) / 18994566708350000000000)
theorem q11EdgeS005G036082F00U_exact : q11EdgeS005G036082X + frequencyEdge 0 = q11EdgeS005G036082F00U := by
  have hBridge1 : q11EdgeS005G036082X = N3.frac (-89238703287522527088071) (679239036534770486605000) := by simp only [q11EdgeS005G036082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-89238703287522527088071 : Int) * 2 + (1 : Int) * 679239036534770486605000) * (679239036534770486605000 : Int) = (250380814979862716214429 : Int) * 679239036534770486605000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G036082X + frequencyEdge 0) = N3.frac (250380814979862716214429) (679239036534770486605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G036082F00U = N3.frac (250380814979862716214429) (679239036534770486605000) := by simp only [q11EdgeS005G036082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (250380814979862716214429 : Int) * 679239036534770486605000 = (250380814979862716214429 : Int) * 679239036534770486605000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G036082X + frequencyEdge 0) = q11EdgeS005G036082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G036082F00LogArgument_exact : q11EdgeS005G036082F00U ^ 2 + q11EdgeS005G036082Y ^ 2 = q11EdgeS005G036082F00LogArgument := by
  have hBridge1 : q11EdgeS005G036082F00U = N3.frac (250380814979862716214429) (679239036534770486605000) := by simp only [q11EdgeS005G036082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (461365668752683275891641698903748484426025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (250380814979862716214429 : Int) * (250380814979862716214429 : Int) * (461365668752683275891641698903748484426025000000 : Int) = (62690552509980245948170405757530620704307796041 : Int) * 679239036534770486605000 * 679239036534770486605000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082F00U * q11EdgeS005G036082F00U) = N3.frac (62690552509980245948170405757530620704307796041) (461365668752683275891641698903748484426025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082F00U ^ 2) = (q11EdgeS005G036082F00U * q11EdgeS005G036082F00U) := pow_two q11EdgeS005G036082F00U
  have hBridge8 : (q11EdgeS005G036082F00U ^ 2) = N3.frac (62690552509980245948170405757530620704307796041) (461365668752683275891641698903748484426025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((62690552509980245948170405757530620704307796041 : Int) * 18454626750107331035665667956149939377041 + (707155386298397981761056100000000000000 : Int) * 461365668752683275891641698903748484426025000000) * (461365668752683275891641698903748484426025000000 : Int) = (80369437167440195492196808257530620704307796041 : Int) * 461365668752683275891641698903748484426025000000 * 18454626750107331035665667956149939377041 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G036082F00U ^ 2) + (q11EdgeS005G036082Y ^ 2)) = N3.frac (80369437167440195492196808257530620704307796041) (461365668752683275891641698903748484426025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G036082F00LogArgument = N3.frac (80369437167440195492196808257530620704307796041) (461365668752683275891641698903748484426025000000) := by simp only [q11EdgeS005G036082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (461365668752683275891641698903748484426025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (461365668752683275891641698903748484426025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (80369437167440195492196808257530620704307796041 : Int) * 461365668752683275891641698903748484426025000000 = (80369437167440195492196808257530620704307796041 : Int) * 461365668752683275891641698903748484426025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G036082F00U ^ 2) + (q11EdgeS005G036082Y ^ 2)) = q11EdgeS005G036082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G036082F00AtanArgument_exact : q11EdgeS005G036082F00U / q11EdgeS005G036082Y = q11EdgeS005G036082F00AtanArgument := by
  have hBridge1 : q11EdgeS005G036082F00U = N3.frac (250380814979862716214429) (679239036534770486605000) := by simp only [q11EdgeS005G036082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082Y = N3.frac (26592393391690000000) (135847807306954097321) := by simp only [q11EdgeS005G036082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (18994566708350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (26592393391690000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (250380814979862716214429 : Int) * 135847807306954097321 * (18994566708350000000000 : Int) = (35768687854266102316347 : Int) * 679239036534770486605000 * (26592393391690000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082F00U / q11EdgeS005G036082Y) = N3.frac (35768687854266102316347) (18994566708350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G036082F00AtanArgument = N3.frac (35768687854266102316347) (18994566708350000000000) := by simp only [q11EdgeS005G036082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (18994566708350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (18994566708350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (35768687854266102316347 : Int) * 18994566708350000000000 = (35768687854266102316347 : Int) * 18994566708350000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G036082F00U / q11EdgeS005G036082Y) = q11EdgeS005G036082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G036082F00LogK : Int := -2
def q11EdgeS005G036082F00LogDown : Rat := ((383067647501 : Rat) / 549755813888)
def q11EdgeS005G036082F00LogUp : Rat := ((766135295003 : Rat) / 1099511627776)
def q11EdgeS005G036082F00LogY : Rat := ((-166688166387 : Rat) / 932823461389)
theorem q11EdgeS005G036082F00LogK_exact : logRed q11EdgeS005G036082F00LogArgument = q11EdgeS005G036082F00LogK := by
  have hBridge1 : q11EdgeS005G036082F00LogArgument = N3.frac (80369437167440195492196808257530620704307796041) (461365668752683275891641698903748484426025000000) := by simp only [q11EdgeS005G036082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (461365668752683275891641698903748484426025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-224087681007076528670784029208106155242001818439 : Int) * 80369437167440195492196808257530620704307796041 + (39035849475722124342818785105455675475373721133 : Int) * 461365668752683275891641698903748484426025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G036082F00LogArgument.num = (80369437167440195492196808257530620704307796041 : Int) ∧ q11EdgeS005G036082F00LogArgument.den = (461365668752683275891641698903748484426025000000 : Nat) := N3.canonical hInt2 (-224087681007076528670784029208106155242001818439) (39035849475722124342818785105455675475373721133) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 155 ≤ 80369437167440195492196808257530620704307796041 := by decide +kernel
  have hInt6 : (80369437167440195492196808257530620704307796041 : Nat) < 2 ^ (155 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 80369437167440195492196808257530620704307796041 = 155 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 158 ≤ 461365668752683275891641698903748484426025000000 := by decide +kernel
  have hInt9 : (461365668752683275891641698903748484426025000000 : Nat) < 2 ^ (158 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 461365668752683275891641698903748484426025000000 = 158 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := by decide +kernel
  have hInt12 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (461365668752683275891641698903748484426025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (57670708594085409486455212362968560553253125000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (80369437167440195492196808257530620704307796041 : Int) * 8 * (57670708594085409486455212362968560553253125000 : Int) = (80369437167440195492196808257530620704307796041 : Int) * 461365668752683275891641698903748484426025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G036082F00LogArgument / pow2z (-3 : Int)) = N3.frac (80369437167440195492196808257530620704307796041) (57670708594085409486455212362968560553253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : 0 < (57670708594085409486455212362968560553253125000 : Int) := by decide +kernel
  have hInt42 : (4 : Int) * 57670708594085409486455212362968560553253125000 < (80369437167440195492196808257530620704307796041 : Int) * 3 := by decide +kernel
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS005G036082F00LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (155 : Int) - 158 = -3 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G036082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G036082F00LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 80369437167440195492196808257530620704307796041 : Int) - (Nat.log2 461365668752683275891641698903748484426025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS005G036082F00LogArgument (-3) he hBridge43
theorem q11EdgeS005G036082F00LogDown_exact : rdn (q11EdgeS005G036082F00LogArgument / pow2z q11EdgeS005G036082F00LogK) = q11EdgeS005G036082F00LogDown := by
  have hInt1 : (-2 : Int) < 0 := by decide +kernel
  have hInt2 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS005G036082F00LogK = pow2z (-2 : Int) := by simp only [q11EdgeS005G036082F00LogK]
  have hBridge9 : pow2z q11EdgeS005G036082F00LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G036082F00LogArgument = N3.frac (80369437167440195492196808257530620704307796041) (461365668752683275891641698903748484426025000000) := by simp only [q11EdgeS005G036082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (461365668752683275891641698903748484426025000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (115341417188170818972910424725937121106506250000 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (80369437167440195492196808257530620704307796041 : Int) * 4 * (115341417188170818972910424725937121106506250000 : Int) = (80369437167440195492196808257530620704307796041 : Int) * 461365668752683275891641698903748484426025000000 * (1 : Int) := by decide +kernel
  have hBridge16 : (q11EdgeS005G036082F00LogArgument / pow2z q11EdgeS005G036082F00LogK) = N3.frac (80369437167440195492196808257530620704307796041) (115341417188170818972910424725937121106506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (115341417188170818972910424725937121106506250000 : Nat) := by decide +kernel
  have hInt18 : (766135295002 : Int) * 115341417188170818972910424725937121106506250000 ≤ (80369437167440195492196808257530620704307796041 : Int) * 1099511627776 := by decide +kernel
  have hInt19 : (80369437167440195492196808257530620704307796041 : Int) * 1099511627776 < ((766135295002 : Int)+1) * 115341417188170818972910424725937121106506250000 := by decide +kernel
  have hBridge20 : (rdn (q11EdgeS005G036082F00LogArgument / pow2z q11EdgeS005G036082F00LogK)) = N3.frac (766135295002) 1099511627776 := root129_rdn_cert (766135295002 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G036082F00LogDown = N3.frac (383067647501) (549755813888) := by simp only [q11EdgeS005G036082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (766135295002 : Int) * 549755813888 = (383067647501 : Int) * 1099511627776 := by decide +kernel
  have hBridge25 : (rdn (q11EdgeS005G036082F00LogArgument / pow2z q11EdgeS005G036082F00LogK)) = q11EdgeS005G036082F00LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS005G036082F00LogUp_exact : rup (q11EdgeS005G036082F00LogArgument / pow2z q11EdgeS005G036082F00LogK) = q11EdgeS005G036082F00LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge8 : ((1 : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-2 : Int) < 0 := by decide +kernel
  have hInt10 : (-(-2 : Int)).toNat = 2 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 2 = 4 := by decide +kernel
  have hBridge12 : (2 : Rat) ^ 2 = 4 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-2 : Int) = ((1 : Rat) / (4 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS005G036082F00LogK = pow2z (-2 : Int) := by simp only [q11EdgeS005G036082F00LogK]
  have hBridge16 : pow2z q11EdgeS005G036082F00LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS005G036082F00LogArgument = N3.frac (80369437167440195492196808257530620704307796041) (461365668752683275891641698903748484426025000000) := by simp only [q11EdgeS005G036082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (461365668752683275891641698903748484426025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (115341417188170818972910424725937121106506250000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (80369437167440195492196808257530620704307796041 : Int) * 4 * (115341417188170818972910424725937121106506250000 : Int) = (80369437167440195492196808257530620704307796041 : Int) * 461365668752683275891641698903748484426025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G036082F00LogArgument / pow2z q11EdgeS005G036082F00LogK) = N3.frac (80369437167440195492196808257530620704307796041) (115341417188170818972910424725937121106506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (115341417188170818972910424725937121106506250000 : Nat) := by decide +kernel
  have hInt25 : ((766135295003 : Int)-1) * 115341417188170818972910424725937121106506250000 < (80369437167440195492196808257530620704307796041 : Int) * 1099511627776 := by decide +kernel
  have hInt26 : (80369437167440195492196808257530620704307796041 : Int) * 1099511627776 ≤ (766135295003 : Int) * 115341417188170818972910424725937121106506250000 := by decide +kernel
  have hBridge27 : (rup (q11EdgeS005G036082F00LogArgument / pow2z q11EdgeS005G036082F00LogK)) = N3.frac (766135295003) 1099511627776 := root129_rup_cert (766135295003 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS005G036082F00LogUp = N3.frac (766135295003) (1099511627776) := by simp only [q11EdgeS005G036082F00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt29 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (766135295003 : Int) * 1099511627776 = (766135295003 : Int) * 1099511627776 := by decide +kernel
  have hBridge32 : (rup (q11EdgeS005G036082F00LogArgument / pow2z q11EdgeS005G036082F00LogK)) = q11EdgeS005G036082F00LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS005G036082F00LogY_exact : logCoordinate q11EdgeS005G036082F00LogDown = q11EdgeS005G036082F00LogY := by
  have hBridge1 : q11EdgeS005G036082F00LogDown = N3.frac (383067647501) (549755813888) := by simp only [q11EdgeS005G036082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((383067647501 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-166688166387 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G036082F00LogDown - (1 : Rat)) = N3.frac (-166688166387) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((383067647501 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (932823461389 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G036082F00LogDown + (1 : Rat)) = N3.frac (932823461389) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (932823461389 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (932823461389 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-166688166387 : Int) * 549755813888 * (932823461389 : Int) = (-166688166387 : Int) * 549755813888 * (932823461389 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G036082F00LogDown - (1 : Rat)) / (q11EdgeS005G036082F00LogDown + (1 : Rat))) = N3.frac (-166688166387) (932823461389) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G036082F00LogDown = ((q11EdgeS005G036082F00LogDown - (1 : Rat)) / (q11EdgeS005G036082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G036082F00LogDown = N3.frac (-166688166387) (932823461389) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G036082F00LogY = N3.frac (-166688166387) (932823461389) := by simp only [q11EdgeS005G036082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (932823461389 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (932823461389 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-166688166387 : Int) * 932823461389 = (-166688166387 : Int) * 932823461389 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G036082F00LogDown = q11EdgeS005G036082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G036082F00LogH0 : Rat := ((194152523688549734099891986328449645618155831740762559486277024427897964445106927898291299345715069033521789769481791860332 : Rat) / 192068141558352104496630259119682399101964230950530113709926704373076513389461455333388017303839891609791780492404959981385)
def q11EdgeS005G036082F00LogH1 : Rat := ((225055202829253111427835889419521662848349108866749136228041472683922011260305446891345223625130689 : Rat) / 662182452477978038655303743763815414701778512044061449593702684446225267114190292279203678372451555)
def q11EdgeS005G036082F00LogH2 : Rat := ((51919228188528072719214844698863192306159439169701946893564899923526994272 : Rat) / 253663214877849659016153278738917222190492420481387758377448500294299516985)
def q11EdgeS005G036082F00LogH3 : Rat := ((8541209787707111801209253755019568795951111329575 : Rat) / 58302686525181844303147453895453221676035119040157)
def q11EdgeS005G036082F00LogH4 : Rat := ((9821820214616448681606452 : Rat) / 86145801401657762207122779)
def q11EdgeS005G036082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G036082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G036082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G036082F00LogP1 : Rat := ((27784944813460196633769 : Rat) / 870159610117755173809321)
def q11EdgeS005G036082F00LogP2 : Rat := ((772003158287028681114011855322126319111145361 : Rat) / 757177747080283692248668232408483398390066481041)
def q11EdgeS005G036082F00LogP3 : Rat := ((21450065148822068773203721836498844115036001847804310280302240295609 : Rat) / 658865493189219893548450074646538239455824468782825346434931169595583161)
def q11EdgeS005G036082F00LogP4 : Rat := ((595988876405147060595569684498290357173384141511807830210330315028604763038065609271820321 : Rat) / 573318140673574059441821423172134558183358019085767488825716609910151746419212374267708812443681)
def q11EdgeS005G036082F00LogP5 : Rat := ((16559518040353160982482487863192305400033515648361707014060963883599097771627332394785626442033202720035209019849 : Rat) / 498878289761953518173065608103071166498608392079298996649160271098900034777821961904903941048934783402056572707545350601)
def q11EdgeS005G036082F00LogP6 : Rat := ((460105294888711119387388337205817493237806617383499968089313539590980579331036497734354167142759671746829368333314464317329815704680881 : Rat) / 434103738115473965932218323750243213946545122052390999007994533882071756986328908491607387164337103198005899864025954448979334255609719666751921)
theorem q11EdgeS005G036082F00LogH6_exact : hsum (q11EdgeS005G036082F00LogY ^ 2) 6 0 = q11EdgeS005G036082F00LogH6 := by
  have hBridge1 : q11EdgeS005G036082F00LogY = N3.frac (-166688166387) (932823461389) := by simp only [q11EdgeS005G036082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (932823461389 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (932823461389 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (870159610117755173809321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-166688166387 : Int) * (-166688166387 : Int) * (870159610117755173809321 : Int) = (27784944813460196633769 : Int) * 932823461389 * 932823461389 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082F00LogY * q11EdgeS005G036082F00LogY) = N3.frac (27784944813460196633769) (870159610117755173809321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082F00LogY ^ 2) = (q11EdgeS005G036082F00LogY * q11EdgeS005G036082F00LogY) := pow_two q11EdgeS005G036082F00LogY
  have hBridge8 : (q11EdgeS005G036082F00LogY ^ 2) = N3.frac (27784944813460196633769) (870159610117755173809321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082F00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G036082F00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G036082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G036082F00LogH5_exact : hsum (q11EdgeS005G036082F00LogY ^ 2) 5 1 = q11EdgeS005G036082F00LogH5 := by
  have hBridge1 : q11EdgeS005G036082F00LogY = N3.frac (-166688166387) (932823461389) := by simp only [q11EdgeS005G036082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (932823461389 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (932823461389 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (870159610117755173809321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-166688166387 : Int) * (-166688166387 : Int) * (870159610117755173809321 : Int) = (27784944813460196633769 : Int) * 932823461389 * 932823461389 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082F00LogY * q11EdgeS005G036082F00LogY) = N3.frac (27784944813460196633769) (870159610117755173809321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082F00LogY ^ 2) = (q11EdgeS005G036082F00LogY * q11EdgeS005G036082F00LogY) := pow_two q11EdgeS005G036082F00LogY
  have hBridge8 : (q11EdgeS005G036082F00LogY ^ 2) = N3.frac (27784944813460196633769) (870159610117755173809321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082F00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G036082F00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G036082F00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G036082F00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (870159610117755173809321 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (27784944813460196633769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 870159610117755173809321 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G036082F00LogY ^ 2) * q11EdgeS005G036082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G036082F00LogY ^ 2) * q11EdgeS005G036082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G036082F00LogY ^ 2) * q11EdgeS005G036082F00LogH6)) = q11EdgeS005G036082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G036082F00LogY ^ 2) 5 0 q11EdgeS005G036082F00LogH6 q11EdgeS005G036082F00LogH5 q11EdgeS005G036082F00LogH6_exact hBridge32
theorem q11EdgeS005G036082F00LogH4_exact : hsum (q11EdgeS005G036082F00LogY ^ 2) 4 2 = q11EdgeS005G036082F00LogH4 := by
  have hBridge1 : q11EdgeS005G036082F00LogY = N3.frac (-166688166387) (932823461389) := by simp only [q11EdgeS005G036082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (932823461389 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (932823461389 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (870159610117755173809321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-166688166387 : Int) * (-166688166387 : Int) * (870159610117755173809321 : Int) = (27784944813460196633769 : Int) * 932823461389 * 932823461389 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082F00LogY * q11EdgeS005G036082F00LogY) = N3.frac (27784944813460196633769) (870159610117755173809321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082F00LogY ^ 2) = (q11EdgeS005G036082F00LogY * q11EdgeS005G036082F00LogY) := pow_two q11EdgeS005G036082F00LogY
  have hBridge8 : (q11EdgeS005G036082F00LogY ^ 2) = N3.frac (27784944813460196633769) (870159610117755173809321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082F00LogH4 = N3.frac (9821820214616448681606452) (86145801401657762207122779) := by simp only [q11EdgeS005G036082F00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G036082F00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G036082F00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (870159610117755173809321 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9571755711295306911902531 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (27784944813460196633769 : Int) * (1 : Int) * (9571755711295306911902531 : Int) = (27784944813460196633769 : Int) * 870159610117755173809321 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G036082F00LogY ^ 2) * q11EdgeS005G036082F00LogH5) = N3.frac (27784944813460196633769) (9571755711295306911902531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9571755711295306911902531 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (86145801401657762207122779 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 9571755711295306911902531 + (27784944813460196633769 : Int) * 9) * (86145801401657762207122779 : Int) = (9821820214616448681606452 : Int) * 9 * 9571755711295306911902531 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G036082F00LogY ^ 2) * q11EdgeS005G036082F00LogH5)) = N3.frac (9821820214616448681606452) (86145801401657762207122779) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (86145801401657762207122779 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (86145801401657762207122779 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9821820214616448681606452 : Int) * 86145801401657762207122779 = (9821820214616448681606452 : Int) * 86145801401657762207122779 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G036082F00LogY ^ 2) * q11EdgeS005G036082F00LogH5)) = q11EdgeS005G036082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G036082F00LogY ^ 2) 4 1 q11EdgeS005G036082F00LogH5 q11EdgeS005G036082F00LogH4 q11EdgeS005G036082F00LogH5_exact hBridge32
theorem q11EdgeS005G036082F00LogH3_exact : hsum (q11EdgeS005G036082F00LogY ^ 2) 3 3 = q11EdgeS005G036082F00LogH3 := by
  have hBridge1 : q11EdgeS005G036082F00LogY = N3.frac (-166688166387) (932823461389) := by simp only [q11EdgeS005G036082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (932823461389 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (932823461389 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (870159610117755173809321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-166688166387 : Int) * (-166688166387 : Int) * (870159610117755173809321 : Int) = (27784944813460196633769 : Int) * 932823461389 * 932823461389 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082F00LogY * q11EdgeS005G036082F00LogY) = N3.frac (27784944813460196633769) (870159610117755173809321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082F00LogY ^ 2) = (q11EdgeS005G036082F00LogY * q11EdgeS005G036082F00LogY) := pow_two q11EdgeS005G036082F00LogY
  have hBridge8 : (q11EdgeS005G036082F00LogY ^ 2) = N3.frac (27784944813460196633769) (870159610117755173809321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082F00LogH3 = N3.frac (8541209787707111801209253755019568795951111329575) (58302686525181844303147453895453221676035119040157) := by simp only [q11EdgeS005G036082F00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G036082F00LogH4 = N3.frac (9821820214616448681606452) (86145801401657762207122779) := by simp only [q11EdgeS005G036082F00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (870159610117755173809321 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (86145801401657762207122779 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (8328955217883120614735350556493317382290731291451 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (27784944813460196633769 : Int) * (9821820214616448681606452 : Int) * (8328955217883120614735350556493317382290731291451 : Int) = (30322081403427312353414742646607344808625719732 : Int) * 870159610117755173809321 * 86145801401657762207122779 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G036082F00LogY ^ 2) * q11EdgeS005G036082F00LogH4) = N3.frac (30322081403427312353414742646607344808625719732) (8328955217883120614735350556493317382290731291451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (8328955217883120614735350556493317382290731291451 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (58302686525181844303147453895453221676035119040157 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 8328955217883120614735350556493317382290731291451 + (30322081403427312353414742646607344808625719732 : Int) * 7) * (58302686525181844303147453895453221676035119040157 : Int) = (8541209787707111801209253755019568795951111329575 : Int) * 7 * 8328955217883120614735350556493317382290731291451 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G036082F00LogY ^ 2) * q11EdgeS005G036082F00LogH4)) = N3.frac (8541209787707111801209253755019568795951111329575) (58302686525181844303147453895453221676035119040157) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (58302686525181844303147453895453221676035119040157 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (58302686525181844303147453895453221676035119040157 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8541209787707111801209253755019568795951111329575 : Int) * 58302686525181844303147453895453221676035119040157 = (8541209787707111801209253755019568795951111329575 : Int) * 58302686525181844303147453895453221676035119040157 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G036082F00LogY ^ 2) * q11EdgeS005G036082F00LogH4)) = q11EdgeS005G036082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G036082F00LogY ^ 2) 3 2 q11EdgeS005G036082F00LogH4 q11EdgeS005G036082F00LogH3 q11EdgeS005G036082F00LogH4_exact hBridge32
theorem q11EdgeS005G036082F00LogH2_exact : hsum (q11EdgeS005G036082F00LogY ^ 2) 2 4 = q11EdgeS005G036082F00LogH2 := by
  have hBridge1 : q11EdgeS005G036082F00LogY = N3.frac (-166688166387) (932823461389) := by simp only [q11EdgeS005G036082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (932823461389 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (932823461389 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (870159610117755173809321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-166688166387 : Int) * (-166688166387 : Int) * (870159610117755173809321 : Int) = (27784944813460196633769 : Int) * 932823461389 * 932823461389 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082F00LogY * q11EdgeS005G036082F00LogY) = N3.frac (27784944813460196633769) (870159610117755173809321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082F00LogY ^ 2) = (q11EdgeS005G036082F00LogY * q11EdgeS005G036082F00LogY) := pow_two q11EdgeS005G036082F00LogY
  have hBridge8 : (q11EdgeS005G036082F00LogY ^ 2) = N3.frac (27784944813460196633769) (870159610117755173809321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082F00LogH2 = N3.frac (51919228188528072719214844698863192306159439169701946893564899923526994272) (253663214877849659016153278738917222190492420481387758377448500294299516985) := by simp only [q11EdgeS005G036082F00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G036082F00LogH3 = N3.frac (8541209787707111801209253755019568795951111329575) (58302686525181844303147453895453221676035119040157) := by simp only [q11EdgeS005G036082F00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (870159610117755173809321 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (58302686525181844303147453895453221676035119040157 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (50732642975569931803230655747783444438098484096277551675489700058859903397 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (27784944813460196633769 : Int) * (8541209787707111801209253755019568795951111329575 : Int) * (50732642975569931803230655747783444438098484096277551675489700058859903397 : Int) = (237317042591628183196837790215949573612191014684879043615039972933418175 : Int) * 870159610117755173809321 * 58302686525181844303147453895453221676035119040157 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G036082F00LogY ^ 2) * q11EdgeS005G036082F00LogH3) = N3.frac (237317042591628183196837790215949573612191014684879043615039972933418175) (50732642975569931803230655747783444438098484096277551675489700058859903397) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (50732642975569931803230655747783444438098484096277551675489700058859903397 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (253663214877849659016153278738917222190492420481387758377448500294299516985 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 50732642975569931803230655747783444438098484096277551675489700058859903397 + (237317042591628183196837790215949573612191014684879043615039972933418175 : Int) * 5) * (253663214877849659016153278738917222190492420481387758377448500294299516985 : Int) = (51919228188528072719214844698863192306159439169701946893564899923526994272 : Int) * 5 * 50732642975569931803230655747783444438098484096277551675489700058859903397 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G036082F00LogY ^ 2) * q11EdgeS005G036082F00LogH3)) = N3.frac (51919228188528072719214844698863192306159439169701946893564899923526994272) (253663214877849659016153278738917222190492420481387758377448500294299516985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (253663214877849659016153278738917222190492420481387758377448500294299516985 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (253663214877849659016153278738917222190492420481387758377448500294299516985 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (51919228188528072719214844698863192306159439169701946893564899923526994272 : Int) * 253663214877849659016153278738917222190492420481387758377448500294299516985 = (51919228188528072719214844698863192306159439169701946893564899923526994272 : Int) * 253663214877849659016153278738917222190492420481387758377448500294299516985 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G036082F00LogY ^ 2) * q11EdgeS005G036082F00LogH3)) = q11EdgeS005G036082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G036082F00LogY ^ 2) 2 3 q11EdgeS005G036082F00LogH3 q11EdgeS005G036082F00LogH2 q11EdgeS005G036082F00LogH3_exact hBridge32
theorem q11EdgeS005G036082F00LogH1_exact : hsum (q11EdgeS005G036082F00LogY ^ 2) 1 5 = q11EdgeS005G036082F00LogH1 := by
  have hBridge1 : q11EdgeS005G036082F00LogY = N3.frac (-166688166387) (932823461389) := by simp only [q11EdgeS005G036082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (932823461389 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (932823461389 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (870159610117755173809321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-166688166387 : Int) * (-166688166387 : Int) * (870159610117755173809321 : Int) = (27784944813460196633769 : Int) * 932823461389 * 932823461389 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082F00LogY * q11EdgeS005G036082F00LogY) = N3.frac (27784944813460196633769) (870159610117755173809321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082F00LogY ^ 2) = (q11EdgeS005G036082F00LogY * q11EdgeS005G036082F00LogY) := pow_two q11EdgeS005G036082F00LogY
  have hBridge8 : (q11EdgeS005G036082F00LogY ^ 2) = N3.frac (27784944813460196633769) (870159610117755173809321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082F00LogH1 = N3.frac (225055202829253111427835889419521662848349108866749136228041472683922011260305446891345223625130689) (662182452477978038655303743763815414701778512044061449593702684446225267114190292279203678372451555) := by simp only [q11EdgeS005G036082F00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G036082F00LogH2 = N3.frac (51919228188528072719214844698863192306159439169701946893564899923526994272) (253663214877849659016153278738917222190492420481387758377448500294299516985) := by simp only [q11EdgeS005G036082F00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (870159610117755173809321 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (253663214877849659016153278738917222190492420481387758377448500294299516985 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (220727484159326012885101247921271804900592837348020483197900894815408422371396764093067892790817185 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (27784944813460196633769 : Int) * (51919228188528072719214844698863192306159439169701946893564899923526994272 : Int) * (220727484159326012885101247921271804900592837348020483197900894815408422371396764093067892790817185 : Int) = (1442572889975699514244880499416619315918757172909551010046859289504529629636227599425776944771168 : Int) * 870159610117755173809321 * 253663214877849659016153278738917222190492420481387758377448500294299516985 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G036082F00LogY ^ 2) * q11EdgeS005G036082F00LogH2) = N3.frac (1442572889975699514244880499416619315918757172909551010046859289504529629636227599425776944771168) (220727484159326012885101247921271804900592837348020483197900894815408422371396764093067892790817185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (220727484159326012885101247921271804900592837348020483197900894815408422371396764093067892790817185 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (662182452477978038655303743763815414701778512044061449593702684446225267114190292279203678372451555 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 220727484159326012885101247921271804900592837348020483197900894815408422371396764093067892790817185 + (1442572889975699514244880499416619315918757172909551010046859289504529629636227599425776944771168 : Int) * 3) * (662182452477978038655303743763815414701778512044061449593702684446225267114190292279203678372451555 : Int) = (225055202829253111427835889419521662848349108866749136228041472683922011260305446891345223625130689 : Int) * 3 * 220727484159326012885101247921271804900592837348020483197900894815408422371396764093067892790817185 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G036082F00LogY ^ 2) * q11EdgeS005G036082F00LogH2)) = N3.frac (225055202829253111427835889419521662848349108866749136228041472683922011260305446891345223625130689) (662182452477978038655303743763815414701778512044061449593702684446225267114190292279203678372451555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (662182452477978038655303743763815414701778512044061449593702684446225267114190292279203678372451555 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (662182452477978038655303743763815414701778512044061449593702684446225267114190292279203678372451555 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (225055202829253111427835889419521662848349108866749136228041472683922011260305446891345223625130689 : Int) * 662182452477978038655303743763815414701778512044061449593702684446225267114190292279203678372451555 = (225055202829253111427835889419521662848349108866749136228041472683922011260305446891345223625130689 : Int) * 662182452477978038655303743763815414701778512044061449593702684446225267114190292279203678372451555 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G036082F00LogY ^ 2) * q11EdgeS005G036082F00LogH2)) = q11EdgeS005G036082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G036082F00LogY ^ 2) 1 4 q11EdgeS005G036082F00LogH2 q11EdgeS005G036082F00LogH1 q11EdgeS005G036082F00LogH2_exact hBridge32
theorem q11EdgeS005G036082F00LogH0_exact : hsum (q11EdgeS005G036082F00LogY ^ 2) 0 6 = q11EdgeS005G036082F00LogH0 := by
  have hBridge1 : q11EdgeS005G036082F00LogY = N3.frac (-166688166387) (932823461389) := by simp only [q11EdgeS005G036082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (932823461389 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (932823461389 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (870159610117755173809321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-166688166387 : Int) * (-166688166387 : Int) * (870159610117755173809321 : Int) = (27784944813460196633769 : Int) * 932823461389 * 932823461389 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082F00LogY * q11EdgeS005G036082F00LogY) = N3.frac (27784944813460196633769) (870159610117755173809321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082F00LogY ^ 2) = (q11EdgeS005G036082F00LogY * q11EdgeS005G036082F00LogY) := pow_two q11EdgeS005G036082F00LogY
  have hBridge8 : (q11EdgeS005G036082F00LogY ^ 2) = N3.frac (27784944813460196633769) (870159610117755173809321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082F00LogH0 = N3.frac (194152523688549734099891986328449645618155831740762559486277024427897964445106927898291299345715069033521789769481791860332) (192068141558352104496630259119682399101964230950530113709926704373076513389461455333388017303839891609791780492404959981385) := by simp only [q11EdgeS005G036082F00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G036082F00LogH1 = N3.frac (225055202829253111427835889419521662848349108866749136228041472683922011260305446891345223625130689) (662182452477978038655303743763815414701778512044061449593702684446225267114190292279203678372451555) := by simp only [q11EdgeS005G036082F00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (870159610117755173809321 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (662182452477978038655303743763815414701778512044061449593702684446225267114190292279203678372451555 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (192068141558352104496630259119682399101964230950530113709926704373076513389461455333388017303839891609791780492404959981385 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (27784944813460196633769 : Int) * (225055202829253111427835889419521662848349108866749136228041472683922011260305446891345223625130689 : Int) * (192068141558352104496630259119682399101964230950530113709926704373076513389461455333388017303839891609791780492404959981385 : Int) = (2084382130197629603261727208767246516191600790232445776350320054821451055645472564903282041875177423730009277076831878947 : Int) * 870159610117755173809321 * 662182452477978038655303743763815414701778512044061449593702684446225267114190292279203678372451555 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G036082F00LogY ^ 2) * q11EdgeS005G036082F00LogH1) = N3.frac (2084382130197629603261727208767246516191600790232445776350320054821451055645472564903282041875177423730009277076831878947) (192068141558352104496630259119682399101964230950530113709926704373076513389461455333388017303839891609791780492404959981385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (192068141558352104496630259119682399101964230950530113709926704373076513389461455333388017303839891609791780492404959981385 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (192068141558352104496630259119682399101964230950530113709926704373076513389461455333388017303839891609791780492404959981385 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 192068141558352104496630259119682399101964230950530113709926704373076513389461455333388017303839891609791780492404959981385 + (2084382130197629603261727208767246516191600790232445776350320054821451055645472564903282041875177423730009277076831878947 : Int) * 1) * (192068141558352104496630259119682399101964230950530113709926704373076513389461455333388017303839891609791780492404959981385 : Int) = (194152523688549734099891986328449645618155831740762559486277024427897964445106927898291299345715069033521789769481791860332 : Int) * 1 * 192068141558352104496630259119682399101964230950530113709926704373076513389461455333388017303839891609791780492404959981385 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G036082F00LogY ^ 2) * q11EdgeS005G036082F00LogH1)) = N3.frac (194152523688549734099891986328449645618155831740762559486277024427897964445106927898291299345715069033521789769481791860332) (192068141558352104496630259119682399101964230950530113709926704373076513389461455333388017303839891609791780492404959981385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (192068141558352104496630259119682399101964230950530113709926704373076513389461455333388017303839891609791780492404959981385 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (192068141558352104496630259119682399101964230950530113709926704373076513389461455333388017303839891609791780492404959981385 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (194152523688549734099891986328449645618155831740762559486277024427897964445106927898291299345715069033521789769481791860332 : Int) * 192068141558352104496630259119682399101964230950530113709926704373076513389461455333388017303839891609791780492404959981385 = (194152523688549734099891986328449645618155831740762559486277024427897964445106927898291299345715069033521789769481791860332 : Int) * 192068141558352104496630259119682399101964230950530113709926704373076513389461455333388017303839891609791780492404959981385 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G036082F00LogY ^ 2) * q11EdgeS005G036082F00LogH1)) = q11EdgeS005G036082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G036082F00LogY ^ 2) 0 5 q11EdgeS005G036082F00LogH1 q11EdgeS005G036082F00LogH0 q11EdgeS005G036082F00LogH1_exact hBridge32
theorem q11EdgeS005G036082F00LogP0_exact : (q11EdgeS005G036082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G036082F00LogP0 := by
  have hBridge1 : q11EdgeS005G036082F00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G036082F00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G036082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G036082F00LogP1_exact : (q11EdgeS005G036082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G036082F00LogP1 := by
  have hBridge1 : q11EdgeS005G036082F00LogP1 = N3.frac (27784944813460196633769) (870159610117755173809321) := by simp only [q11EdgeS005G036082F00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082F00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G036082F00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082F00LogY = N3.frac (-166688166387) (932823461389) := by simp only [q11EdgeS005G036082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (932823461389 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (932823461389 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (870159610117755173809321 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-166688166387 : Int) * (-166688166387 : Int) * (870159610117755173809321 : Int) = (27784944813460196633769 : Int) * 932823461389 * 932823461389 := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082F00LogY * q11EdgeS005G036082F00LogY) = N3.frac (27784944813460196633769) (870159610117755173809321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082F00LogY ^ 2) = (q11EdgeS005G036082F00LogY * q11EdgeS005G036082F00LogY) := pow_two q11EdgeS005G036082F00LogY
  have hBridge10 : (q11EdgeS005G036082F00LogY ^ 2) = N3.frac (27784944813460196633769) (870159610117755173809321) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (870159610117755173809321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (870159610117755173809321 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (27784944813460196633769 : Int) * (870159610117755173809321 : Int) = (27784944813460196633769 : Int) * 1 * 870159610117755173809321 := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082F00LogP0 * (q11EdgeS005G036082F00LogY ^ 2)) = N3.frac (27784944813460196633769) (870159610117755173809321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (870159610117755173809321 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (870159610117755173809321 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (27784944813460196633769 : Int) * 870159610117755173809321 = (27784944813460196633769 : Int) * 870159610117755173809321 := by decide +kernel
  have hBridge19 : (q11EdgeS005G036082F00LogP0 * (q11EdgeS005G036082F00LogY ^ 2)) = q11EdgeS005G036082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082F00LogY ^ 2) 0 q11EdgeS005G036082F00LogP0 q11EdgeS005G036082F00LogP1 q11EdgeS005G036082F00LogP0_exact hBridge19
theorem q11EdgeS005G036082F00LogP2_exact : (q11EdgeS005G036082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G036082F00LogP2 := by
  have hBridge1 : q11EdgeS005G036082F00LogP2 = N3.frac (772003158287028681114011855322126319111145361) (757177747080283692248668232408483398390066481041) := by simp only [q11EdgeS005G036082F00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082F00LogP1 = N3.frac (27784944813460196633769) (870159610117755173809321) := by simp only [q11EdgeS005G036082F00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082F00LogY = N3.frac (-166688166387) (932823461389) := by simp only [q11EdgeS005G036082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (932823461389 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (932823461389 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (870159610117755173809321 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-166688166387 : Int) * (-166688166387 : Int) * (870159610117755173809321 : Int) = (27784944813460196633769 : Int) * 932823461389 * 932823461389 := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082F00LogY * q11EdgeS005G036082F00LogY) = N3.frac (27784944813460196633769) (870159610117755173809321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082F00LogY ^ 2) = (q11EdgeS005G036082F00LogY * q11EdgeS005G036082F00LogY) := pow_two q11EdgeS005G036082F00LogY
  have hBridge10 : (q11EdgeS005G036082F00LogY ^ 2) = N3.frac (27784944813460196633769) (870159610117755173809321) := hBridge9.trans hBridge8
  have hInt11 : (870159610117755173809321 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (870159610117755173809321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (757177747080283692248668232408483398390066481041 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (27784944813460196633769 : Int) * (27784944813460196633769 : Int) * (757177747080283692248668232408483398390066481041 : Int) = (772003158287028681114011855322126319111145361 : Int) * 870159610117755173809321 * 870159610117755173809321 := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082F00LogP1 * (q11EdgeS005G036082F00LogY ^ 2)) = N3.frac (772003158287028681114011855322126319111145361) (757177747080283692248668232408483398390066481041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (757177747080283692248668232408483398390066481041 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (757177747080283692248668232408483398390066481041 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (772003158287028681114011855322126319111145361 : Int) * 757177747080283692248668232408483398390066481041 = (772003158287028681114011855322126319111145361 : Int) * 757177747080283692248668232408483398390066481041 := by decide +kernel
  have hBridge19 : (q11EdgeS005G036082F00LogP1 * (q11EdgeS005G036082F00LogY ^ 2)) = q11EdgeS005G036082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082F00LogY ^ 2) 1 q11EdgeS005G036082F00LogP1 q11EdgeS005G036082F00LogP2 q11EdgeS005G036082F00LogP1_exact hBridge19
theorem q11EdgeS005G036082F00LogP3_exact : (q11EdgeS005G036082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G036082F00LogP3 := by
  have hBridge1 : q11EdgeS005G036082F00LogP3 = N3.frac (21450065148822068773203721836498844115036001847804310280302240295609) (658865493189219893548450074646538239455824468782825346434931169595583161) := by simp only [q11EdgeS005G036082F00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082F00LogP2 = N3.frac (772003158287028681114011855322126319111145361) (757177747080283692248668232408483398390066481041) := by simp only [q11EdgeS005G036082F00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082F00LogY = N3.frac (-166688166387) (932823461389) := by simp only [q11EdgeS005G036082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (932823461389 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (932823461389 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (870159610117755173809321 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-166688166387 : Int) * (-166688166387 : Int) * (870159610117755173809321 : Int) = (27784944813460196633769 : Int) * 932823461389 * 932823461389 := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082F00LogY * q11EdgeS005G036082F00LogY) = N3.frac (27784944813460196633769) (870159610117755173809321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082F00LogY ^ 2) = (q11EdgeS005G036082F00LogY * q11EdgeS005G036082F00LogY) := pow_two q11EdgeS005G036082F00LogY
  have hBridge10 : (q11EdgeS005G036082F00LogY ^ 2) = N3.frac (27784944813460196633769) (870159610117755173809321) := hBridge9.trans hBridge8
  have hInt11 : (757177747080283692248668232408483398390066481041 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (870159610117755173809321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (658865493189219893548450074646538239455824468782825346434931169595583161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (772003158287028681114011855322126319111145361 : Int) * (27784944813460196633769 : Int) * (658865493189219893548450074646538239455824468782825346434931169595583161 : Int) = (21450065148822068773203721836498844115036001847804310280302240295609 : Int) * 757177747080283692248668232408483398390066481041 * 870159610117755173809321 := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082F00LogP2 * (q11EdgeS005G036082F00LogY ^ 2)) = N3.frac (21450065148822068773203721836498844115036001847804310280302240295609) (658865493189219893548450074646538239455824468782825346434931169595583161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (658865493189219893548450074646538239455824468782825346434931169595583161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (658865493189219893548450074646538239455824468782825346434931169595583161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (21450065148822068773203721836498844115036001847804310280302240295609 : Int) * 658865493189219893548450074646538239455824468782825346434931169595583161 = (21450065148822068773203721836498844115036001847804310280302240295609 : Int) * 658865493189219893548450074646538239455824468782825346434931169595583161 := by decide +kernel
  have hBridge19 : (q11EdgeS005G036082F00LogP2 * (q11EdgeS005G036082F00LogY ^ 2)) = q11EdgeS005G036082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082F00LogY ^ 2) 2 q11EdgeS005G036082F00LogP2 q11EdgeS005G036082F00LogP3 q11EdgeS005G036082F00LogP2_exact hBridge19
theorem q11EdgeS005G036082F00LogP4_exact : (q11EdgeS005G036082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G036082F00LogP4 := by
  have hBridge1 : q11EdgeS005G036082F00LogP4 = N3.frac (595988876405147060595569684498290357173384141511807830210330315028604763038065609271820321) (573318140673574059441821423172134558183358019085767488825716609910151746419212374267708812443681) := by simp only [q11EdgeS005G036082F00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082F00LogP3 = N3.frac (21450065148822068773203721836498844115036001847804310280302240295609) (658865493189219893548450074646538239455824468782825346434931169595583161) := by simp only [q11EdgeS005G036082F00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082F00LogY = N3.frac (-166688166387) (932823461389) := by simp only [q11EdgeS005G036082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (932823461389 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (932823461389 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (870159610117755173809321 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-166688166387 : Int) * (-166688166387 : Int) * (870159610117755173809321 : Int) = (27784944813460196633769 : Int) * 932823461389 * 932823461389 := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082F00LogY * q11EdgeS005G036082F00LogY) = N3.frac (27784944813460196633769) (870159610117755173809321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082F00LogY ^ 2) = (q11EdgeS005G036082F00LogY * q11EdgeS005G036082F00LogY) := pow_two q11EdgeS005G036082F00LogY
  have hBridge10 : (q11EdgeS005G036082F00LogY ^ 2) = N3.frac (27784944813460196633769) (870159610117755173809321) := hBridge9.trans hBridge8
  have hInt11 : (658865493189219893548450074646538239455824468782825346434931169595583161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (870159610117755173809321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (573318140673574059441821423172134558183358019085767488825716609910151746419212374267708812443681 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (21450065148822068773203721836498844115036001847804310280302240295609 : Int) * (27784944813460196633769 : Int) * (573318140673574059441821423172134558183358019085767488825716609910151746419212374267708812443681 : Int) = (595988876405147060595569684498290357173384141511807830210330315028604763038065609271820321 : Int) * 658865493189219893548450074646538239455824468782825346434931169595583161 * 870159610117755173809321 := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082F00LogP3 * (q11EdgeS005G036082F00LogY ^ 2)) = N3.frac (595988876405147060595569684498290357173384141511807830210330315028604763038065609271820321) (573318140673574059441821423172134558183358019085767488825716609910151746419212374267708812443681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (573318140673574059441821423172134558183358019085767488825716609910151746419212374267708812443681 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (573318140673574059441821423172134558183358019085767488825716609910151746419212374267708812443681 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (595988876405147060595569684498290357173384141511807830210330315028604763038065609271820321 : Int) * 573318140673574059441821423172134558183358019085767488825716609910151746419212374267708812443681 = (595988876405147060595569684498290357173384141511807830210330315028604763038065609271820321 : Int) * 573318140673574059441821423172134558183358019085767488825716609910151746419212374267708812443681 := by decide +kernel
  have hBridge19 : (q11EdgeS005G036082F00LogP3 * (q11EdgeS005G036082F00LogY ^ 2)) = q11EdgeS005G036082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082F00LogY ^ 2) 3 q11EdgeS005G036082F00LogP3 q11EdgeS005G036082F00LogP4 q11EdgeS005G036082F00LogP3_exact hBridge19
theorem q11EdgeS005G036082F00LogP5_exact : (q11EdgeS005G036082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G036082F00LogP5 := by
  have hBridge1 : q11EdgeS005G036082F00LogP5 = N3.frac (16559518040353160982482487863192305400033515648361707014060963883599097771627332394785626442033202720035209019849) (498878289761953518173065608103071166498608392079298996649160271098900034777821961904903941048934783402056572707545350601) := by simp only [q11EdgeS005G036082F00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082F00LogP4 = N3.frac (595988876405147060595569684498290357173384141511807830210330315028604763038065609271820321) (573318140673574059441821423172134558183358019085767488825716609910151746419212374267708812443681) := by simp only [q11EdgeS005G036082F00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082F00LogY = N3.frac (-166688166387) (932823461389) := by simp only [q11EdgeS005G036082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (932823461389 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (932823461389 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (870159610117755173809321 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-166688166387 : Int) * (-166688166387 : Int) * (870159610117755173809321 : Int) = (27784944813460196633769 : Int) * 932823461389 * 932823461389 := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082F00LogY * q11EdgeS005G036082F00LogY) = N3.frac (27784944813460196633769) (870159610117755173809321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082F00LogY ^ 2) = (q11EdgeS005G036082F00LogY * q11EdgeS005G036082F00LogY) := pow_two q11EdgeS005G036082F00LogY
  have hBridge10 : (q11EdgeS005G036082F00LogY ^ 2) = N3.frac (27784944813460196633769) (870159610117755173809321) := hBridge9.trans hBridge8
  have hInt11 : (573318140673574059441821423172134558183358019085767488825716609910151746419212374267708812443681 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (870159610117755173809321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (498878289761953518173065608103071166498608392079298996649160271098900034777821961904903941048934783402056572707545350601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (595988876405147060595569684498290357173384141511807830210330315028604763038065609271820321 : Int) * (27784944813460196633769 : Int) * (498878289761953518173065608103071166498608392079298996649160271098900034777821961904903941048934783402056572707545350601 : Int) = (16559518040353160982482487863192305400033515648361707014060963883599097771627332394785626442033202720035209019849 : Int) * 573318140673574059441821423172134558183358019085767488825716609910151746419212374267708812443681 * 870159610117755173809321 := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082F00LogP4 * (q11EdgeS005G036082F00LogY ^ 2)) = N3.frac (16559518040353160982482487863192305400033515648361707014060963883599097771627332394785626442033202720035209019849) (498878289761953518173065608103071166498608392079298996649160271098900034777821961904903941048934783402056572707545350601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (498878289761953518173065608103071166498608392079298996649160271098900034777821961904903941048934783402056572707545350601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (498878289761953518173065608103071166498608392079298996649160271098900034777821961904903941048934783402056572707545350601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (16559518040353160982482487863192305400033515648361707014060963883599097771627332394785626442033202720035209019849 : Int) * 498878289761953518173065608103071166498608392079298996649160271098900034777821961904903941048934783402056572707545350601 = (16559518040353160982482487863192305400033515648361707014060963883599097771627332394785626442033202720035209019849 : Int) * 498878289761953518173065608103071166498608392079298996649160271098900034777821961904903941048934783402056572707545350601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G036082F00LogP4 * (q11EdgeS005G036082F00LogY ^ 2)) = q11EdgeS005G036082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082F00LogY ^ 2) 4 q11EdgeS005G036082F00LogP4 q11EdgeS005G036082F00LogP5 q11EdgeS005G036082F00LogP4_exact hBridge19
theorem q11EdgeS005G036082F00LogP6_exact : (q11EdgeS005G036082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G036082F00LogP6 := by
  have hBridge1 : q11EdgeS005G036082F00LogP6 = N3.frac (460105294888711119387388337205817493237806617383499968089313539590980579331036497734354167142759671746829368333314464317329815704680881) (434103738115473965932218323750243213946545122052390999007994533882071756986328908491607387164337103198005899864025954448979334255609719666751921) := by simp only [q11EdgeS005G036082F00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082F00LogP5 = N3.frac (16559518040353160982482487863192305400033515648361707014060963883599097771627332394785626442033202720035209019849) (498878289761953518173065608103071166498608392079298996649160271098900034777821961904903941048934783402056572707545350601) := by simp only [q11EdgeS005G036082F00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082F00LogY = N3.frac (-166688166387) (932823461389) := by simp only [q11EdgeS005G036082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (932823461389 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (932823461389 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (870159610117755173809321 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-166688166387 : Int) * (-166688166387 : Int) * (870159610117755173809321 : Int) = (27784944813460196633769 : Int) * 932823461389 * 932823461389 := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082F00LogY * q11EdgeS005G036082F00LogY) = N3.frac (27784944813460196633769) (870159610117755173809321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082F00LogY ^ 2) = (q11EdgeS005G036082F00LogY * q11EdgeS005G036082F00LogY) := pow_two q11EdgeS005G036082F00LogY
  have hBridge10 : (q11EdgeS005G036082F00LogY ^ 2) = N3.frac (27784944813460196633769) (870159610117755173809321) := hBridge9.trans hBridge8
  have hInt11 : (498878289761953518173065608103071166498608392079298996649160271098900034777821961904903941048934783402056572707545350601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (870159610117755173809321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (434103738115473965932218323750243213946545122052390999007994533882071756986328908491607387164337103198005899864025954448979334255609719666751921 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (16559518040353160982482487863192305400033515648361707014060963883599097771627332394785626442033202720035209019849 : Int) * (27784944813460196633769 : Int) * (434103738115473965932218323750243213946545122052390999007994533882071756986328908491607387164337103198005899864025954448979334255609719666751921 : Int) = (460105294888711119387388337205817493237806617383499968089313539590980579331036497734354167142759671746829368333314464317329815704680881 : Int) * 498878289761953518173065608103071166498608392079298996649160271098900034777821961904903941048934783402056572707545350601 * 870159610117755173809321 := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082F00LogP5 * (q11EdgeS005G036082F00LogY ^ 2)) = N3.frac (460105294888711119387388337205817493237806617383499968089313539590980579331036497734354167142759671746829368333314464317329815704680881) (434103738115473965932218323750243213946545122052390999007994533882071756986328908491607387164337103198005899864025954448979334255609719666751921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (434103738115473965932218323750243213946545122052390999007994533882071756986328908491607387164337103198005899864025954448979334255609719666751921 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (434103738115473965932218323750243213946545122052390999007994533882071756986328908491607387164337103198005899864025954448979334255609719666751921 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (460105294888711119387388337205817493237806617383499968089313539590980579331036497734354167142759671746829368333314464317329815704680881 : Int) * 434103738115473965932218323750243213946545122052390999007994533882071756986328908491607387164337103198005899864025954448979334255609719666751921 = (460105294888711119387388337205817493237806617383499968089313539590980579331036497734354167142759671746829368333314464317329815704680881 : Int) * 434103738115473965932218323750243213946545122052390999007994533882071756986328908491607387164337103198005899864025954448979334255609719666751921 := by decide +kernel
  have hBridge19 : (q11EdgeS005G036082F00LogP5 * (q11EdgeS005G036082F00LogY ^ 2)) = q11EdgeS005G036082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082F00LogY ^ 2) 5 q11EdgeS005G036082F00LogP5 q11EdgeS005G036082F00LogP6 q11EdgeS005G036082F00LogP5_exact hBridge19
def q11EdgeS005G036082F00LogPositive : QI := ⟨((-1921459205923 : Rat) / 1099511627776), ((-480364801265 : Rat) / 274877906944)⟩
theorem q11EdgeS005G036082F00LogPositive_exact : logPos q11EdgeS005G036082F00LogArgument q11EdgeS005G036082F00LogK = q11EdgeS005G036082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G036082F00LogArgument q11EdgeS005G036082F00LogK q11EdgeS005G036082F00LogDown q11EdgeS005G036082F00LogUp q11EdgeS005G036082F00LogY q11EdgeS005G036082F00LogH0 q11EdgeS005G036082F00LogP6 q11EdgeS005G036082F00LogPositive
    q11EdgeS005G036082F00LogDown_exact q11EdgeS005G036082F00LogUp_exact q11EdgeS005G036082F00LogY_exact q11EdgeS005G036082F00LogH0_exact q11EdgeS005G036082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082F00LogDown = N3.frac (383067647501) (549755813888) := by simp only [q11EdgeS005G036082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G036082F00LogUp = N3.frac (766135295003) (1099511627776) := by simp only [q11EdgeS005G036082F00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G036082F00LogY = N3.frac (-166688166387) (932823461389) := by simp only [q11EdgeS005G036082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G036082F00LogH0 = N3.frac (194152523688549734099891986328449645618155831740762559486277024427897964445106927898291299345715069033521789769481791860332) (192068141558352104496630259119682399101964230950530113709926704373076513389461455333388017303839891609791780492404959981385) := by simp only [q11EdgeS005G036082F00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G036082F00LogP6 = N3.frac (460105294888711119387388337205817493237806617383499968089313539590980579331036497734354167142759671746829368333314464317329815704680881) (434103738115473965932218323750243213946545122052390999007994533882071756986328908491607387164337103198005899864025954448979334255609719666751921) := by simp only [q11EdgeS005G036082F00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (383067647501 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G036082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (932823461389 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-166688166387 : Int) * 1 < (0 : Int) * 932823461389 := by decide +kernel
  have hBridge16 : q11EdgeS005G036082F00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G036082F00LogY) = N3.frac (166688166387) (932823461389) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-166688166387) (932823461389))
  have hInt18 : (932823461389 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (192068141558352104496630259119682399101964230950530113709926704373076513389461455333388017303839891609791780492404959981385 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (179165668631014450639379269798538119548634019064140906295373592662778556438897039398688425281983755012504548004486481594947580706243765 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-166688166387 : Int) * (194152523688549734099891986328449645618155831740762559486277024427897964445106927898291299345715069033521789769481791860332 : Int) * (179165668631014450639379269798538119548634019064140906295373592662778556438897039398688425281983755012504548004486481594947580706243765 : Int) = (-32362928173052937044367403095844543760550344749298605365908529891012719382084593725516792318332977662552871373685415296381922681060484 : Int) * 932823461389 * 192068141558352104496630259119682399101964230950530113709926704373076513389461455333388017303839891609791780492404959981385 := by decide +kernel
  have hBridge22 : (q11EdgeS005G036082F00LogY * q11EdgeS005G036082F00LogH0) = N3.frac (-32362928173052937044367403095844543760550344749298605365908529891012719382084593725516792318332977662552871373685415296381922681060484) (179165668631014450639379269798538119548634019064140906295373592662778556438897039398688425281983755012504548004486481594947580706243765) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (179165668631014450639379269798538119548634019064140906295373592662778556438897039398688425281983755012504548004486481594947580706243765 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (179165668631014450639379269798538119548634019064140906295373592662778556438897039398688425281983755012504548004486481594947580706243765 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-32362928173052937044367403095844543760550344749298605365908529891012719382084593725516792318332977662552871373685415296381922681060484 : Int) * (179165668631014450639379269798538119548634019064140906295373592662778556438897039398688425281983755012504548004486481594947580706243765 : Int) = (-64725856346105874088734806191689087521100689498597210731817059782025438764169187451033584636665955325105742747370830592763845362120968 : Int) * 1 * 179165668631014450639379269798538119548634019064140906295373592662778556438897039398688425281983755012504548004486481594947580706243765 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G036082F00LogY * q11EdgeS005G036082F00LogH0)) = N3.frac (-64725856346105874088734806191689087521100689498597210731817059782025438764169187451033584636665955325105742747370830592763845362120968) (179165668631014450639379269798538119548634019064140906295373592662778556438897039398688425281983755012504548004486481594947580706243765) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (932823461389 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (434103738115473965932218323750243213946545122052390999007994533882071756986328908491607387164337103198005899864025954448979334255609719666751921 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (404942151590780396683207360915953302364224299970784847498265126379065815882464175571175437751039185982805164953604415270031346778446678390211474525985078269 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (166688166387 : Int) * (460105294888711119387388337205817493237806617383499968089313539590980579331036497734354167142759671746829368333314464317329815704680881 : Int) * (404942151590780396683207360915953302364224299970784847498265126379065815882464175571175437751039185982805164953604415270031346778446678390211474525985078269 : Int) = (76694107949949179716422008661546568977178756797350489269280685763953282732017464887513775938679132546488996688441630303320846687737892346865746947 : Int) * 932823461389 * 434103738115473965932218323750243213946545122052390999007994533882071756986328908491607387164337103198005899864025954448979334255609719666751921 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G036082F00LogY) * q11EdgeS005G036082F00LogP6) = N3.frac (76694107949949179716422008661546568977178756797350489269280685763953282732017464887513775938679132546488996688441630303320846687737892346865746947) (404942151590780396683207360915953302364224299970784847498265126379065815882464175571175437751039185982805164953604415270031346778446678390211474525985078269) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (932823461389 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (932823461389 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (870159610117755173809321 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-166688166387 : Int) * (-166688166387 : Int) * (870159610117755173809321 : Int) = (27784944813460196633769 : Int) * 932823461389 * 932823461389 := by decide +kernel
  have hBridge37 : (q11EdgeS005G036082F00LogY * q11EdgeS005G036082F00LogY) = N3.frac (27784944813460196633769) (870159610117755173809321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G036082F00LogY ^ 2) = (q11EdgeS005G036082F00LogY * q11EdgeS005G036082F00LogY) := pow_two q11EdgeS005G036082F00LogY
  have hBridge39 : (q11EdgeS005G036082F00LogY ^ 2) = N3.frac (27784944813460196633769) (870159610117755173809321) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (870159610117755173809321 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (870159610117755173809321 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 870159610117755173809321 - (27784944813460196633769 : Int) * 1) * (870159610117755173809321 : Int) = (842374665304294977175552 : Int) * 1 * 870159610117755173809321 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G036082F00LogY ^ 2)) = N3.frac (842374665304294977175552) (870159610117755173809321) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (404942151590780396683207360915953302364224299970784847498265126379065815882464175571175437751039185982805164953604415270031346778446678390211474525985078269 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (870159610117755173809321 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (392012000382002648088891437423318350599422842363914578256893088544967458226214236518871276195952824483030143161720095423242707051978345855537799779768598528 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (842374665304294977175552 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (76694107949949179716422008661546568977178756797350489269280685763953282732017464887513775938679132546488996688441630303320846687737892346865746947 : Int) * 870159610117755173809321 * (392012000382002648088891437423318350599422842363914578256893088544967458226214236518871276195952824483030143161720095423242707051978345855537799779768598528 : Int) = (76694107949949179716422008661546568977178756797350489269280685763953282732017464887513775938679132546488996688441630303320846687737892346865746947 : Int) * 404942151590780396683207360915953302364224299970784847498265126379065815882464175571175437751039185982805164953604415270031346778446678390211474525985078269 * (842374665304294977175552 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G036082F00LogY) * q11EdgeS005G036082F00LogP6) / ((1 : Rat) - (q11EdgeS005G036082F00LogY ^ 2))) = N3.frac (76694107949949179716422008661546568977178756797350489269280685763953282732017464887513775938679132546488996688441630303320846687737892346865746947) (392012000382002648088891437423318350599422842363914578256893088544967458226214236518871276195952824483030143161720095423242707051978345855537799779768598528) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (392012000382002648088891437423318350599422842363914578256893088544967458226214236518871276195952824483030143161720095423242707051978345855537799779768598528 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (196006000191001324044445718711659175299711421181957289128446544272483729113107118259435638097976412241515071580860047711621353525989172927768899889884299264 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (76694107949949179716422008661546568977178756797350489269280685763953282732017464887513775938679132546488996688441630303320846687737892346865746947 : Int) * (196006000191001324044445718711659175299711421181957289128446544272483729113107118259435638097976412241515071580860047711621353525989172927768899889884299264 : Int) = (76694107949949179716422008661546568977178756797350489269280685763953282732017464887513775938679132546488996688441630303320846687737892346865746947 : Int) * 1 * 392012000382002648088891437423318350599422842363914578256893088544967458226214236518871276195952824483030143161720095423242707051978345855537799779768598528 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G036082F00LogY) * q11EdgeS005G036082F00LogP6) / ((1 : Rat) - (q11EdgeS005G036082F00LogY ^ 2)))) = N3.frac (76694107949949179716422008661546568977178756797350489269280685763953282732017464887513775938679132546488996688441630303320846687737892346865746947) (196006000191001324044445718711659175299711421181957289128446544272483729113107118259435638097976412241515071580860047711621353525989172927768899889884299264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS005G036082F00LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS005G036082F00LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS005G036082F00LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (q11EdgeS005G036082F00LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((766135295003 : Int) * 549755813888 - (383067647501 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeS005G036082F00LogUp - q11EdgeS005G036082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (766135295002 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (383067647501 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (766135295002 : Int) = (1 : Int) * 1099511627776 * (383067647501 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G036082F00LogUp - q11EdgeS005G036082F00LogDown) / q11EdgeS005G036082F00LogDown) = N3.frac (1) (766135295002) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (179165668631014450639379269798538119548634019064140906295373592662778556438897039398688425281983755012504548004486481594947580706243765 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (196006000191001324044445718711659175299711421181957289128446544272483729113107118259435638097976412241515071580860047711621353525989172927768899889884299264 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (980030000955006620222228593558295876498557105909786445642232721362418645565535591297178190489882061207575357904300238558106767629945864638844499449421496320 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-64725856346105874088734806191689087521100689498597210731817059782025438764169187451033584636665955325105742747370830592763845362120968 : Int) * 196006000191001324044445718711659175299711421181957289128446544272483729113107118259435638097976412241515071580860047711621353525989172927768899889884299264 - (76694107949949179716422008661546568977178756797350489269280685763953282732017464887513775938679132546488996688441630303320846687737892346865746947 : Int) * 179165668631014450639379269798538119548634019064140906295373592662778556438897039398688425281983755012504548004486481594947580706243765) * (980030000955006620222228593558295876498557105909786445642232721362418645565535591297178190489882061207575357904300238558106767629945864638844499449421496320 : Int) = (-354048192435969323642840100973227271242589565162501364365407307319967162023766658227610187473341693281295560257540725990671026305635849358135924135554683919 : Int) * 179165668631014450639379269798538119548634019064140906295373592662778556438897039398688425281983755012504548004486481594947580706243765 * 196006000191001324044445718711659175299711421181957289128446544272483729113107118259435638097976412241515071580860047711621353525989172927768899889884299264 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G036082F00LogY * q11EdgeS005G036082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G036082F00LogY) * q11EdgeS005G036082F00LogP6) / ((1 : Rat) - (q11EdgeS005G036082F00LogY ^ 2))))) = N3.frac (-354048192435969323642840100973227271242589565162501364365407307319967162023766658227610187473341693281295560257540725990671026305635849358135924135554683919) (980030000955006620222228593558295876498557105909786445642232721362418645565535591297178190489882061207575357904300238558106767629945864638844499449421496320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G036082F00LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (980030000955006620222228593558295876498557105909786445642232721362418645565535591297178190489882061207575357904300238558106767629945864638844499449421496320 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (93462944121838247320387706142263019227843962279299397052977821480028023296884116296499079751003461952931915083341621261416126978869043792614412255232000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-354048192435969323642840100973227271242589565162501364365407307319967162023766658227610187473341693281295560257540725990671026305635849358135924135554683919 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 980030000955006620222228593558295876498557105909786445642232721362418645565535591297178190489882061207575357904300238558106767629945864638844499449421496320) * (93462944121838247320387706142263019227843962279299397052977821480028023296884116296499079751003461952931915083341621261416126978869043792614412255232000000000000000000000 : Int) = (-163331819199391939093296583344170912506756755981132233520705894675352528010692122730087852229695405152016523334280048700807566525768373962206765941132113043075948333359327 : Int) * 980030000955006620222228593558295876498557105909786445642232721362418645565535591297178190489882061207575357904300238558106767629945864638844499449421496320 * 250000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G036082F00LogY * q11EdgeS005G036082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G036082F00LogY) * q11EdgeS005G036082F00LogP6) / ((1 : Rat) - (q11EdgeS005G036082F00LogY ^ 2))))) + ((q11EdgeS005G036082F00LogK : Rat) * L2.hi)) = N3.frac (-163331819199391939093296583344170912506756755981132233520705894675352528010692122730087852229695405152016523334280048700807566525768373962206765941132113043075948333359327) (93462944121838247320387706142263019227843962279299397052977821480028023296884116296499079751003461952931915083341621261416126978869043792614412255232000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (179165668631014450639379269798538119548634019064140906295373592662778556438897039398688425281983755012504548004486481594947580706243765 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (196006000191001324044445718711659175299711421181957289128446544272483729113107118259435638097976412241515071580860047711621353525989172927768899889884299264 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (980030000955006620222228593558295876498557105909786445642232721362418645565535591297178190489882061207575357904300238558106767629945864638844499449421496320 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-64725856346105874088734806191689087521100689498597210731817059782025438764169187451033584636665955325105742747370830592763845362120968 : Int) * 196006000191001324044445718711659175299711421181957289128446544272483729113107118259435638097976412241515071580860047711621353525989172927768899889884299264 + (76694107949949179716422008661546568977178756797350489269280685763953282732017464887513775938679132546488996688441630303320846687737892346865746947 : Int) * 179165668631014450639379269798538119548634019064140906295373592662778556438897039398688425281983755012504548004486481594947580706243765) * (980030000955006620222228593558295876498557105909786445642232721362418645565535591297178190489882061207575357904300238558106767629945864638844499449421496320 : Int) = (-354048191669028244143348303809007184627123875390713796391902414627160304384233830907435538598203933894504234792650759106254723272427382480757000666897214449 : Int) * 179165668631014450639379269798538119548634019064140906295373592662778556438897039398688425281983755012504548004486481594947580706243765 * 196006000191001324044445718711659175299711421181957289128446544272483729113107118259435638097976412241515071580860047711621353525989172927768899889884299264 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G036082F00LogY * q11EdgeS005G036082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G036082F00LogY) * q11EdgeS005G036082F00LogP6) / ((1 : Rat) - (q11EdgeS005G036082F00LogY ^ 2))))) = N3.frac (-354048191669028244143348303809007184627123875390713796391902414627160304384233830907435538598203933894504234792650759106254723272427382480757000666897214449) (980030000955006620222228593558295876498557105909786445642232721362418645565535591297178190489882061207575357904300238558106767629945864638844499449421496320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (980030000955006620222228593558295876498557105909786445642232721362418645565535591297178190489882061207575357904300238558106767629945864638844499449421496320 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (766135295002 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (980030000955006620222228593558295876498557105909786445642232721362418645565535591297178190489882061207575357904300238558106767629945864638844499449421496320 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-354048191669028244143348303809007184627123875390713796391902414627160304384233830907435538598203933894504234792650759106254723272427382480757000666897214449 : Int) * 766135295002 + (1 : Int) * 980030000955006620222228593558295876498557105909786445642232721362418645565535591297178190489882061207575357904300238558106767629945864638844499449421496320) * (980030000955006620222228593558295876498557105909786445642232721362418645565535591297178190489882061207575357904300238558106767629945864638844499449421496320 : Int) = (-354048191667749057546218030301600156673212051212726103686067982263317095911982552850051388145792770811898753557065124854235138441716681966732875902340066289 : Int) * 980030000955006620222228593558295876498557105909786445642232721362418645565535591297178190489882061207575357904300238558106767629945864638844499449421496320 * 766135295002 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G036082F00LogY * q11EdgeS005G036082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G036082F00LogY) * q11EdgeS005G036082F00LogP6) / ((1 : Rat) - (q11EdgeS005G036082F00LogY ^ 2))))) + ((q11EdgeS005G036082F00LogUp - q11EdgeS005G036082F00LogDown) / q11EdgeS005G036082F00LogDown)) = N3.frac (-354048191667749057546218030301600156673212051212726103686067982263317095911982552850051388145792770811898753557065124854235138441716681966732875902340066289) (980030000955006620222228593558295876498557105909786445642232721362418645565535591297178190489882061207575357904300238558106767629945864638844499449421496320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G036082F00LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (980030000955006620222228593558295876498557105909786445642232721362418645565535591297178190489882061207575357904300238558106767629945864638844499449421496320 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (93462944121838247320387706142263019227843962279299397052977821480028023296884116296499079751003461952931915083341621261416126978869043792614412255232000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-354048191667749057546218030301600156673212051212726103686067982263317095911982552850051388145792770811898753557065124854235138441716681966732875902340066289 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 980030000955006620222228593558295876498557105909786445642232721362418645565535591297178190489882061207575357904300238558106767629945864638844499449421496320) * (93462944121838247320387706142263019227843962279299397052977821480028023296884116296499079751003461952931915083341621261416126978869043792614412255232000000000000000000000 : Int) = (-163331819126128745381197304829925199481680655523283507969831524170165527831108709527775035932290162837487947143192767925846949595786401471083636881486030226067196559630113 : Int) * 980030000955006620222228593558295876498557105909786445642232721362418645565535591297178190489882061207575357904300238558106767629945864638844499449421496320 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G036082F00LogY * q11EdgeS005G036082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G036082F00LogY) * q11EdgeS005G036082F00LogP6) / ((1 : Rat) - (q11EdgeS005G036082F00LogY ^ 2))))) + ((q11EdgeS005G036082F00LogUp - q11EdgeS005G036082F00LogDown) / q11EdgeS005G036082F00LogDown)) + ((q11EdgeS005G036082F00LogK : Rat) * L2.lo)) = N3.frac (-163331819126128745381197304829925199481680655523283507969831524170165527831108709527775035932290162837487947143192767925846949595786401471083636881486030226067196559630113) (93462944121838247320387706142263019227843962279299397052977821480028023296884116296499079751003461952931915083341621261416126978869043792614412255232000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (93462944121838247320387706142263019227843962279299397052977821480028023296884116296499079751003461952931915083341621261416126978869043792614412255232000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (-1921459205923 : Int) * 93462944121838247320387706142263019227843962279299397052977821480028023296884116296499079751003461952931915083341621261416126978869043792614412255232000000000000000000000 ≤ (-163331819199391939093296583344170912506756755981132233520705894675352528010692122730087852229695405152016523334280048700807566525768373962206765941132113043075948333359327 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (-163331819199391939093296583344170912506756755981132233520705894675352528010692122730087852229695405152016523334280048700807566525768373962206765941132113043075948333359327 : Int) * 1099511627776 < ((-1921459205923 : Int)+1) * 93462944121838247320387706142263019227843962279299397052977821480028023296884116296499079751003461952931915083341621261416126978869043792614412255232000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G036082F00LogY * q11EdgeS005G036082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G036082F00LogY) * q11EdgeS005G036082F00LogP6) / ((1 : Rat) - (q11EdgeS005G036082F00LogY ^ 2))))) + ((q11EdgeS005G036082F00LogK : Rat) * L2.hi))) = N3.frac (-1921459205923) 1099511627776 := root129_rdn_cert (-1921459205923 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (93462944121838247320387706142263019227843962279299397052977821480028023296884116296499079751003461952931915083341621261416126978869043792614412255232000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((-1921459205060 : Int)-1) * 93462944121838247320387706142263019227843962279299397052977821480028023296884116296499079751003461952931915083341621261416126978869043792614412255232000000000000000000000 < (-163331819126128745381197304829925199481680655523283507969831524170165527831108709527775035932290162837487947143192767925846949595786401471083636881486030226067196559630113 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (-163331819126128745381197304829925199481680655523283507969831524170165527831108709527775035932290162837487947143192767925846949595786401471083636881486030226067196559630113 : Int) * 1099511627776 ≤ (-1921459205060 : Int) * 93462944121838247320387706142263019227843962279299397052977821480028023296884116296499079751003461952931915083341621261416126978869043792614412255232000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G036082F00LogY * q11EdgeS005G036082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G036082F00LogY) * q11EdgeS005G036082F00LogP6) / ((1 : Rat) - (q11EdgeS005G036082F00LogY ^ 2))))) + ((q11EdgeS005G036082F00LogUp - q11EdgeS005G036082F00LogDown) / q11EdgeS005G036082F00LogDown)) + ((q11EdgeS005G036082F00LogK : Rat) * L2.lo))) = N3.frac (-1921459205060) 1099511627776 := root129_rup_cert (-1921459205060 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G036082F00LogPositive.lo = N3.frac (-1921459205923) (1099511627776) := by simp only [q11EdgeS005G036082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G036082F00LogPositive.hi = N3.frac (-480364801265) (274877906944) := by simp only [q11EdgeS005G036082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (-1921459205923 : Int) * 1099511627776 = (-1921459205923 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G036082F00LogY * q11EdgeS005G036082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G036082F00LogY) * q11EdgeS005G036082F00LogP6) / ((1 : Rat) - (q11EdgeS005G036082F00LogY ^ 2))))) + ((q11EdgeS005G036082F00LogK : Rat) * L2.hi))) = q11EdgeS005G036082F00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (-1921459205060 : Int) * 274877906944 = (-480364801265 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G036082F00LogY * q11EdgeS005G036082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G036082F00LogY) * q11EdgeS005G036082F00LogP6) / ((1 : Rat) - (q11EdgeS005G036082F00LogY ^ 2))))) + ((q11EdgeS005G036082F00LogUp - q11EdgeS005G036082F00LogDown) / q11EdgeS005G036082F00LogDown)) + ((q11EdgeS005G036082F00LogK : Rat) * L2.lo))) = q11EdgeS005G036082F00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G036082F00LogValue : QI := ⟨((-1921459205923 : Rat) / 1099511627776), ((-480364801265 : Rat) / 274877906944)⟩
theorem q11EdgeS005G036082F00LogValue_exact : logI q11EdgeS005G036082F00LogArgument = q11EdgeS005G036082F00LogValue := by
  refine q11LogI082_exact q11EdgeS005G036082F00LogArgument q11EdgeS005G036082F00LogK q11EdgeS005G036082F00LogPositive q11EdgeS005G036082F00LogValue q11EdgeS005G036082F00LogK_exact q11EdgeS005G036082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082F00LogArgument = N3.frac (80369437167440195492196808257530620704307796041) (461365668752683275891641698903748484426025000000) := by simp only [q11EdgeS005G036082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (461365668752683275891641698903748484426025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 461365668752683275891641698903748484426025000000 < (80369437167440195492196808257530620704307796041 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G036082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G036082F00LogPositive.lo = N3.frac (-1921459205923) (1099511627776) := by simp only [q11EdgeS005G036082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G036082F00LogPositive.hi = N3.frac (-480364801265) (274877906944) := by simp only [q11EdgeS005G036082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G036082F00LogValue.lo = N3.frac (-1921459205923) (1099511627776) := by simp only [q11EdgeS005G036082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G036082F00LogValue.hi = N3.frac (-480364801265) (274877906944) := by simp only [q11EdgeS005G036082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-1921459205923 : Int) * 1099511627776 = (-1921459205923 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G036082F00LogPositive.lo = q11EdgeS005G036082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-480364801265 : Int) * 274877906944 = (-480364801265 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeS005G036082F00LogPositive.hi = q11EdgeS005G036082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G036082F00AtanMagnitude : Rat := ((35768687854266102316347 : Rat) / 18994566708350000000000)
def q11EdgeS005G036082F00AtanReduced : Rat := ((18994566708350000000000 : Rat) / 35768687854266102316347)
def q11EdgeS005G036082F00AtanRatio : Rat := ((2220445562433897683653 : Rat) / 90531942416882204632694)
def q11EdgeS005G036082F00AtanDown : Rat := ((26967340471 : Rat) / 1099511627776)
def q11EdgeS005G036082F00AtanUp : Rat := ((3370917559 : Rat) / 137438953472)
def q11EdgeS005G036082F00AtanIndex : Nat := 2
theorem q11EdgeS005G036082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G036082F00AtanArgument = q11EdgeS005G036082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS005G036082F00AtanArgument = N3.frac (35768687854266102316347) (18994566708350000000000) := by simp only [q11EdgeS005G036082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (18994566708350000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 18994566708350000000000 ≤ (35768687854266102316347 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G036082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G036082F00AtanMagnitude = N3.frac (35768687854266102316347) (18994566708350000000000) := by simp only [q11EdgeS005G036082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (18994566708350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (18994566708350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (35768687854266102316347 : Int) * 18994566708350000000000 = (35768687854266102316347 : Int) * 18994566708350000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G036082F00AtanArgument = q11EdgeS005G036082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G036082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS005G036082F00AtanMagnitude = q11EdgeS005G036082F00AtanReduced := by
  have hBridge1 : q11EdgeS005G036082F00AtanMagnitude = N3.frac (35768687854266102316347) (18994566708350000000000) := by simp only [q11EdgeS005G036082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (18994566708350000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 18994566708350000000000 < (35768687854266102316347 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G036082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (18994566708350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (35768687854266102316347 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (35768687854266102316347 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 18994566708350000000000 * (35768687854266102316347 : Int) = (18994566708350000000000 : Int) * 1 * (35768687854266102316347 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G036082F00AtanMagnitude) = N3.frac (18994566708350000000000) (35768687854266102316347) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G036082F00AtanReduced = N3.frac (18994566708350000000000) (35768687854266102316347) := by simp only [q11EdgeS005G036082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (35768687854266102316347 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (35768687854266102316347 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (18994566708350000000000 : Int) * 35768687854266102316347 = (18994566708350000000000 : Int) * 35768687854266102316347 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G036082F00AtanMagnitude) = q11EdgeS005G036082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G036082F00AtanIndex_exact : atIdx q11EdgeS005G036082F00AtanReduced = q11EdgeS005G036082F00AtanIndex := by
  have hBridge1 : q11EdgeS005G036082F00AtanReduced = N3.frac (18994566708350000000000) (35768687854266102316347) := by simp only [q11EdgeS005G036082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (35768687854266102316347 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 35768687854266102316347 ≤ (18994566708350000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G036082F00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (35768687854266102316347 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 35768687854266102316347 ≤ (18994566708350000000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G036082F00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (35768687854266102316347 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (18994566708350000000000 : Int) * 8 < (5 : Int) * 35768687854266102316347 := by decide +kernel
  have hBridge37 : q11EdgeS005G036082F00AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G036082F00AtanIndex]
theorem q11EdgeS005G036082F00AtanRatio_exact : (q11EdgeS005G036082F00AtanReduced - (q11EdgeS005G036082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS005G036082F00AtanReduced * ((q11EdgeS005G036082F00AtanIndex : Rat) / 4)) = q11EdgeS005G036082F00AtanRatio := by
  have hBridge1 : q11EdgeS005G036082F00AtanReduced = N3.frac (18994566708350000000000) (35768687854266102316347) := by simp only [q11EdgeS005G036082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G036082F00AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G036082F00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G036082F00AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G036082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (35768687854266102316347 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (71537375708532204632694 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((18994566708350000000000 : Int) * 2 - (1 : Int) * 35768687854266102316347) * (71537375708532204632694 : Int) = (2220445562433897683653 : Int) * 35768687854266102316347 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G036082F00AtanReduced - ((q11EdgeS005G036082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (2220445562433897683653) (71537375708532204632694) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (35768687854266102316347 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (35768687854266102316347 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (18994566708350000000000 : Int) * (1 : Int) * (35768687854266102316347 : Int) = (9497283354175000000000 : Int) * 35768687854266102316347 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G036082F00AtanReduced * ((q11EdgeS005G036082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (9497283354175000000000) (35768687854266102316347) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (35768687854266102316347 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (35768687854266102316347 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 35768687854266102316347 + (9497283354175000000000 : Int) * 1) * (35768687854266102316347 : Int) = (45265971208441102316347 : Int) * 1 * 35768687854266102316347 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G036082F00AtanReduced * ((q11EdgeS005G036082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (45265971208441102316347) (35768687854266102316347) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (71537375708532204632694 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (35768687854266102316347 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (90531942416882204632694 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (45265971208441102316347 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (2220445562433897683653 : Int) * 35768687854266102316347 * (90531942416882204632694 : Int) = (2220445562433897683653 : Int) * 71537375708532204632694 * (45265971208441102316347 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G036082F00AtanReduced - ((q11EdgeS005G036082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G036082F00AtanReduced * ((q11EdgeS005G036082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (2220445562433897683653) (90531942416882204632694) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G036082F00AtanRatio = N3.frac (2220445562433897683653) (90531942416882204632694) := by simp only [q11EdgeS005G036082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (90531942416882204632694 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (90531942416882204632694 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (2220445562433897683653 : Int) * 90531942416882204632694 = (2220445562433897683653 : Int) * 90531942416882204632694 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G036082F00AtanReduced - ((q11EdgeS005G036082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G036082F00AtanReduced * ((q11EdgeS005G036082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G036082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G036082F00AtanDown_exact : rdn q11EdgeS005G036082F00AtanRatio = q11EdgeS005G036082F00AtanDown := by
  have hBridge1 : q11EdgeS005G036082F00AtanRatio = N3.frac (2220445562433897683653) (90531942416882204632694) := by simp only [q11EdgeS005G036082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (90531942416882204632694 : Nat) := by decide +kernel
  have hInt3 : (26967340471 : Int) * 90531942416882204632694 ≤ (2220445562433897683653 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (2220445562433897683653 : Int) * 1099511627776 < ((26967340471 : Int)+1) * 90531942416882204632694 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G036082F00AtanRatio) = N3.frac (26967340471) 1099511627776 := root129_rdn_cert (26967340471 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G036082F00AtanDown = N3.frac (26967340471) (1099511627776) := by simp only [q11EdgeS005G036082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (26967340471 : Int) * 1099511627776 = (26967340471 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G036082F00AtanRatio) = q11EdgeS005G036082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G036082F00AtanUp_exact : rup q11EdgeS005G036082F00AtanRatio = q11EdgeS005G036082F00AtanUp := by
  have hBridge1 : q11EdgeS005G036082F00AtanRatio = N3.frac (2220445562433897683653) (90531942416882204632694) := by simp only [q11EdgeS005G036082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (90531942416882204632694 : Nat) := by decide +kernel
  have hInt3 : ((26967340472 : Int)-1) * 90531942416882204632694 < (2220445562433897683653 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (2220445562433897683653 : Int) * 1099511627776 ≤ (26967340472 : Int) * 90531942416882204632694 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G036082F00AtanRatio) = N3.frac (26967340472) 1099511627776 := root129_rup_cert (26967340472 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G036082F00AtanUp = N3.frac (3370917559) (137438953472) := by simp only [q11EdgeS005G036082F00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (26967340472 : Int) * 137438953472 = (3370917559 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G036082F00AtanRatio) = q11EdgeS005G036082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G036082F00AtanH0 : Rat := ((8945702332775980746273821442435520611113733998839743905676247123412333565361792785615122060575780148378257802529229499836693 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G036082F00AtanH1 : Rat := ((2466174961191488814330494665487422050161086121757929133406707423790030983662032592650545987764015867 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G036082F00AtanH2 : Rat := ((1223899146857806982428684138353679632386906977277465711159712287285453090293 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G036082F00AtanH3 : Rat := ((144620998852614744197624486882818632158238194888095 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G036082F00AtanH4 : Rat := ((13291638878692211411251367 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G036082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G036082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G036082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G036082F00AtanP1 : Rat := ((727237452078834501841 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G036082F00AtanP2 : Rat := ((528874311706115108503291176944518632389281 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G036082F00AtanP3 : Rat := ((384617206915102467226490348507473498628697097431963575223166321 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G036082F00AtanP4 : Rat := ((279708037582617004491335271334437425643640322346119666105037295499429739318723696961 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G036082F00AtanP5 : Rat := ((203414160577553273641900536233154988995083389786053591667255091400740219046596292068709856745842280605201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G036082F00AtanP6 : Rat := ((147930395855174745134131099581831296716284029100703675371580186972718311575816834783888003799005832641320342727318356828675041 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G036082F00AtanH6_exact : hsum (-q11EdgeS005G036082F00AtanDown ^ 2) 6 0 = q11EdgeS005G036082F00AtanH6 := by
  have hBridge1 : q11EdgeS005G036082F00AtanDown = N3.frac (26967340471) (1099511627776) := by simp only [q11EdgeS005G036082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26967340471 : Int) * (26967340471 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (727237452078834501841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G036082F00AtanDown * q11EdgeS005G036082F00AtanDown) = N3.frac (727237452078834501841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082F00AtanDown ^ 2) = (q11EdgeS005G036082F00AtanDown * q11EdgeS005G036082F00AtanDown) := pow_two q11EdgeS005G036082F00AtanDown
  have hBridge8 : (q11EdgeS005G036082F00AtanDown ^ 2) = N3.frac (727237452078834501841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082F00AtanDown ^ 2)) = N3.frac (-727237452078834501841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (727237452078834501841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082F00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G036082F00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G036082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G036082F00AtanH5_exact : hsum (-q11EdgeS005G036082F00AtanDown ^ 2) 5 1 = q11EdgeS005G036082F00AtanH5 := by
  have hBridge1 : q11EdgeS005G036082F00AtanDown = N3.frac (26967340471) (1099511627776) := by simp only [q11EdgeS005G036082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26967340471 : Int) * (26967340471 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (727237452078834501841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G036082F00AtanDown * q11EdgeS005G036082F00AtanDown) = N3.frac (727237452078834501841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082F00AtanDown ^ 2) = (q11EdgeS005G036082F00AtanDown * q11EdgeS005G036082F00AtanDown) := pow_two q11EdgeS005G036082F00AtanDown
  have hBridge8 : (q11EdgeS005G036082F00AtanDown ^ 2) = N3.frac (727237452078834501841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082F00AtanDown ^ 2)) = N3.frac (-727237452078834501841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (727237452078834501841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082F00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G036082F00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G036082F00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G036082F00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-727237452078834501841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G036082F00AtanDown ^ 2)) * q11EdgeS005G036082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G036082F00AtanDown ^ 2)) * q11EdgeS005G036082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G036082F00AtanDown ^ 2)) * q11EdgeS005G036082F00AtanH6)) = q11EdgeS005G036082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G036082F00AtanDown ^ 2) 5 0 q11EdgeS005G036082F00AtanH6 q11EdgeS005G036082F00AtanH5 q11EdgeS005G036082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_591d844bc07af2a3 : q11EdgeS005G036082F00AtanH4 = N3.frac (13291638878692211411251367) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G036082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082F00AtanH4_exact : hsum (-q11EdgeS005G036082F00AtanDown ^ 2) 4 2 = q11EdgeS005G036082F00AtanH4 := by
  have hBridge1 : q11EdgeS005G036082F00AtanDown = N3.frac (26967340471) (1099511627776) := by simp only [q11EdgeS005G036082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26967340471 : Int) * (26967340471 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (727237452078834501841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G036082F00AtanDown * q11EdgeS005G036082F00AtanDown) = N3.frac (727237452078834501841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082F00AtanDown ^ 2) = (q11EdgeS005G036082F00AtanDown * q11EdgeS005G036082F00AtanDown) := pow_two q11EdgeS005G036082F00AtanDown
  have hBridge8 : (q11EdgeS005G036082F00AtanDown ^ 2) = N3.frac (727237452078834501841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082F00AtanDown ^ 2)) = N3.frac (-727237452078834501841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (727237452078834501841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082F00AtanH4 = N3.frac (13291638878692211411251367) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_591d844bc07af2a3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G036082F00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G036082F00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-727237452078834501841 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-727237452078834501841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G036082F00AtanDown ^ 2)) * q11EdgeS005G036082F00AtanH5) = N3.frac (-727237452078834501841) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-727237452078834501841 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13291638878692211411251367 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G036082F00AtanDown ^ 2)) * q11EdgeS005G036082F00AtanH5)) = N3.frac (13291638878692211411251367) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13291638878692211411251367 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13291638878692211411251367 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G036082F00AtanDown ^ 2)) * q11EdgeS005G036082F00AtanH5)) = q11EdgeS005G036082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G036082F00AtanDown ^ 2) 4 1 q11EdgeS005G036082F00AtanH5 q11EdgeS005G036082F00AtanH4 q11EdgeS005G036082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5da8c45ccda545a9 : q11EdgeS005G036082F00AtanH3 = N3.frac (144620998852614744197624486882818632158238194888095) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G036082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082F00AtanH3_exact : hsum (-q11EdgeS005G036082F00AtanDown ^ 2) 3 3 = q11EdgeS005G036082F00AtanH3 := by
  have hBridge1 : q11EdgeS005G036082F00AtanDown = N3.frac (26967340471) (1099511627776) := by simp only [q11EdgeS005G036082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26967340471 : Int) * (26967340471 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (727237452078834501841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G036082F00AtanDown * q11EdgeS005G036082F00AtanDown) = N3.frac (727237452078834501841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082F00AtanDown ^ 2) = (q11EdgeS005G036082F00AtanDown * q11EdgeS005G036082F00AtanDown) := pow_two q11EdgeS005G036082F00AtanDown
  have hBridge8 : (q11EdgeS005G036082F00AtanDown ^ 2) = N3.frac (727237452078834501841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082F00AtanDown ^ 2)) = N3.frac (-727237452078834501841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (727237452078834501841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082F00AtanH3 = N3.frac (144620998852614744197624486882818632158238194888095) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5da8c45ccda545a9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G036082F00AtanH4 = N3.frac (13291638878692211411251367) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_591d844bc07af2a3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-727237452078834501841 : Int) * (13291638878692211411251367 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-9666177592092100648615936584769541099875266647 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G036082F00AtanDown ^ 2)) * q11EdgeS005G036082F00AtanH4) = N3.frac (-9666177592092100648615936584769541099875266647) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-9666177592092100648615936584769541099875266647 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144620998852614744197624486882818632158238194888095 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G036082F00AtanDown ^ 2)) * q11EdgeS005G036082F00AtanH4)) = N3.frac (144620998852614744197624486882818632158238194888095) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144620998852614744197624486882818632158238194888095 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144620998852614744197624486882818632158238194888095 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G036082F00AtanDown ^ 2)) * q11EdgeS005G036082F00AtanH4)) = q11EdgeS005G036082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G036082F00AtanDown ^ 2) 3 2 q11EdgeS005G036082F00AtanH4 q11EdgeS005G036082F00AtanH3 q11EdgeS005G036082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4d884dccd19dbdbe : q11EdgeS005G036082F00AtanH2 = N3.frac (1223899146857806982428684138353679632386906977277465711159712287285453090293) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G036082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082F00AtanH2_exact : hsum (-q11EdgeS005G036082F00AtanDown ^ 2) 2 4 = q11EdgeS005G036082F00AtanH2 := by
  have hBridge1 : q11EdgeS005G036082F00AtanDown = N3.frac (26967340471) (1099511627776) := by simp only [q11EdgeS005G036082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26967340471 : Int) * (26967340471 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (727237452078834501841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G036082F00AtanDown * q11EdgeS005G036082F00AtanDown) = N3.frac (727237452078834501841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082F00AtanDown ^ 2) = (q11EdgeS005G036082F00AtanDown * q11EdgeS005G036082F00AtanDown) := pow_two q11EdgeS005G036082F00AtanDown
  have hBridge8 : (q11EdgeS005G036082F00AtanDown ^ 2) = N3.frac (727237452078834501841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082F00AtanDown ^ 2)) = N3.frac (-727237452078834501841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (727237452078834501841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082F00AtanH2 = N3.frac (1223899146857806982428684138353679632386906977277465711159712287285453090293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4d884dccd19dbdbe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G036082F00AtanH3 = N3.frac (144620998852614744197624486882818632158238194888095) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5da8c45ccda545a9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-727237452078834501841 : Int) * (144620998852614744197624486882818632158238194888095 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-105173806722671594508205932232579816307872651467645363712162042066482895 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G036082F00AtanDown ^ 2)) * q11EdgeS005G036082F00AtanH3) = N3.frac (-105173806722671594508205932232579816307872651467645363712162042066482895) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-105173806722671594508205932232579816307872651467645363712162042066482895 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223899146857806982428684138353679632386906977277465711159712287285453090293 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G036082F00AtanDown ^ 2)) * q11EdgeS005G036082F00AtanH3)) = N3.frac (1223899146857806982428684138353679632386906977277465711159712287285453090293) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223899146857806982428684138353679632386906977277465711159712287285453090293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223899146857806982428684138353679632386906977277465711159712287285453090293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G036082F00AtanDown ^ 2)) * q11EdgeS005G036082F00AtanH3)) = q11EdgeS005G036082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G036082F00AtanDown ^ 2) 2 3 q11EdgeS005G036082F00AtanH3 q11EdgeS005G036082F00AtanH2 q11EdgeS005G036082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_827f2491b9eb1084 : q11EdgeS005G036082F00AtanH1 = N3.frac (2466174961191488814330494665487422050161086121757929133406707423790030983662032592650545987764015867) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G036082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082F00AtanH1_exact : hsum (-q11EdgeS005G036082F00AtanDown ^ 2) 1 5 = q11EdgeS005G036082F00AtanH1 := by
  have hBridge1 : q11EdgeS005G036082F00AtanDown = N3.frac (26967340471) (1099511627776) := by simp only [q11EdgeS005G036082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26967340471 : Int) * (26967340471 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (727237452078834501841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G036082F00AtanDown * q11EdgeS005G036082F00AtanDown) = N3.frac (727237452078834501841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082F00AtanDown ^ 2) = (q11EdgeS005G036082F00AtanDown * q11EdgeS005G036082F00AtanDown) := pow_two q11EdgeS005G036082F00AtanDown
  have hBridge8 : (q11EdgeS005G036082F00AtanDown ^ 2) = N3.frac (727237452078834501841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082F00AtanDown ^ 2)) = N3.frac (-727237452078834501841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (727237452078834501841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082F00AtanH1 = N3.frac (2466174961191488814330494665487422050161086121757929133406707423790030983662032592650545987764015867) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_827f2491b9eb1084
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G036082F00AtanH2 = N3.frac (1223899146857806982428684138353679632386906977277465711159712287285453090293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4d884dccd19dbdbe
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-727237452078834501841 : Int) * (1223899146857806982428684138353679632386906977277465711159712287285453090293 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-890065297162330835755405138410642205037601564004815882125633244632799614607242625975222647729413 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G036082F00AtanDown ^ 2)) * q11EdgeS005G036082F00AtanH2) = N3.frac (-890065297162330835755405138410642205037601564004815882125633244632799614607242625975222647729413) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-890065297162330835755405138410642205037601564004815882125633244632799614607242625975222647729413 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466174961191488814330494665487422050161086121757929133406707423790030983662032592650545987764015867 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G036082F00AtanDown ^ 2)) * q11EdgeS005G036082F00AtanH2)) = N3.frac (2466174961191488814330494665487422050161086121757929133406707423790030983662032592650545987764015867) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466174961191488814330494665487422050161086121757929133406707423790030983662032592650545987764015867 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466174961191488814330494665487422050161086121757929133406707423790030983662032592650545987764015867 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G036082F00AtanDown ^ 2)) * q11EdgeS005G036082F00AtanH2)) = q11EdgeS005G036082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G036082F00AtanDown ^ 2) 1 4 q11EdgeS005G036082F00AtanH2 q11EdgeS005G036082F00AtanH1 q11EdgeS005G036082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_dcf386093292c97c : q11EdgeS005G036082F00AtanH0 = N3.frac (8945702332775980746273821442435520611113733998839743905676247123412333565361792785615122060575780148378257802529229499836693) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G036082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082F00AtanH0_exact : hsum (-q11EdgeS005G036082F00AtanDown ^ 2) 0 6 = q11EdgeS005G036082F00AtanH0 := by
  have hBridge1 : q11EdgeS005G036082F00AtanDown = N3.frac (26967340471) (1099511627776) := by simp only [q11EdgeS005G036082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26967340471 : Int) * (26967340471 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (727237452078834501841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G036082F00AtanDown * q11EdgeS005G036082F00AtanDown) = N3.frac (727237452078834501841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082F00AtanDown ^ 2) = (q11EdgeS005G036082F00AtanDown * q11EdgeS005G036082F00AtanDown) := pow_two q11EdgeS005G036082F00AtanDown
  have hBridge8 : (q11EdgeS005G036082F00AtanDown ^ 2) = N3.frac (727237452078834501841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082F00AtanDown ^ 2)) = N3.frac (-727237452078834501841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (727237452078834501841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082F00AtanH0 = N3.frac (8945702332775980746273821442435520611113733998839743905676247123412333565361792785615122060575780148378257802529229499836693) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dcf386093292c97c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G036082F00AtanH1 = N3.frac (2466174961191488814330494665487422050161086121757929133406707423790030983662032592650545987764015867) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_827f2491b9eb1084
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-727237452078834501841 : Int) * (2466174961191488814330494665487422050161086121757929133406707423790030983662032592650545987764015867 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-1793494795157516883938488554915533438696573313515566281987547001010444926561953776599088539897437547146688356340564711147 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G036082F00AtanDown ^ 2)) * q11EdgeS005G036082F00AtanH1) = N3.frac (-1793494795157516883938488554915533438696573313515566281987547001010444926561953776599088539897437547146688356340564711147) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-1793494795157516883938488554915533438696573313515566281987547001010444926561953776599088539897437547146688356340564711147 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8945702332775980746273821442435520611113733998839743905676247123412333565361792785615122060575780148378257802529229499836693 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G036082F00AtanDown ^ 2)) * q11EdgeS005G036082F00AtanH1)) = N3.frac (8945702332775980746273821442435520611113733998839743905676247123412333565361792785615122060575780148378257802529229499836693) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8945702332775980746273821442435520611113733998839743905676247123412333565361792785615122060575780148378257802529229499836693 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8945702332775980746273821442435520611113733998839743905676247123412333565361792785615122060575780148378257802529229499836693 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G036082F00AtanDown ^ 2)) * q11EdgeS005G036082F00AtanH1)) = q11EdgeS005G036082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G036082F00AtanDown ^ 2) 0 5 q11EdgeS005G036082F00AtanH1 q11EdgeS005G036082F00AtanH0 q11EdgeS005G036082F00AtanH1_exact hBridge33
theorem q11EdgeS005G036082F00AtanP0_exact : (q11EdgeS005G036082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G036082F00AtanP0 := by
  have hBridge1 : q11EdgeS005G036082F00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G036082F00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G036082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ed69b8db5e4bf2fa : q11EdgeS005G036082F00AtanP1 = N3.frac (727237452078834501841) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G036082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082F00AtanP1_exact : (q11EdgeS005G036082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G036082F00AtanP1 := by
  have hBridge1 : q11EdgeS005G036082F00AtanP1 = N3.frac (727237452078834501841) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ed69b8db5e4bf2fa
  have hBridge2 : q11EdgeS005G036082F00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G036082F00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082F00AtanDown = N3.frac (26967340471) (1099511627776) := by simp only [q11EdgeS005G036082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26967340471 : Int) * (26967340471 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (727237452078834501841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G036082F00AtanDown * q11EdgeS005G036082F00AtanDown) = N3.frac (727237452078834501841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082F00AtanDown ^ 2) = (q11EdgeS005G036082F00AtanDown * q11EdgeS005G036082F00AtanDown) := pow_two q11EdgeS005G036082F00AtanDown
  have hBridge10 : (q11EdgeS005G036082F00AtanDown ^ 2) = N3.frac (727237452078834501841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (727237452078834501841 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (727237452078834501841 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G036082F00AtanP0 * (q11EdgeS005G036082F00AtanDown ^ 2)) = N3.frac (727237452078834501841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (727237452078834501841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (727237452078834501841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082F00AtanP0 * (q11EdgeS005G036082F00AtanDown ^ 2)) = q11EdgeS005G036082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082F00AtanDown ^ 2) 0 q11EdgeS005G036082F00AtanP0 q11EdgeS005G036082F00AtanP1 q11EdgeS005G036082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f62cb5bd4326ade1 : q11EdgeS005G036082F00AtanP2 = N3.frac (528874311706115108503291176944518632389281) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G036082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082F00AtanP2_exact : (q11EdgeS005G036082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G036082F00AtanP2 := by
  have hBridge1 : q11EdgeS005G036082F00AtanP2 = N3.frac (528874311706115108503291176944518632389281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f62cb5bd4326ade1
  have hBridge2 : q11EdgeS005G036082F00AtanP1 = N3.frac (727237452078834501841) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ed69b8db5e4bf2fa
  have hBridge3 : q11EdgeS005G036082F00AtanDown = N3.frac (26967340471) (1099511627776) := by simp only [q11EdgeS005G036082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26967340471 : Int) * (26967340471 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (727237452078834501841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G036082F00AtanDown * q11EdgeS005G036082F00AtanDown) = N3.frac (727237452078834501841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082F00AtanDown ^ 2) = (q11EdgeS005G036082F00AtanDown * q11EdgeS005G036082F00AtanDown) := pow_two q11EdgeS005G036082F00AtanDown
  have hBridge10 : (q11EdgeS005G036082F00AtanDown ^ 2) = N3.frac (727237452078834501841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (727237452078834501841 : Int) * (727237452078834501841 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (528874311706115108503291176944518632389281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G036082F00AtanP1 * (q11EdgeS005G036082F00AtanDown ^ 2)) = N3.frac (528874311706115108503291176944518632389281) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (528874311706115108503291176944518632389281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (528874311706115108503291176944518632389281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082F00AtanP1 * (q11EdgeS005G036082F00AtanDown ^ 2)) = q11EdgeS005G036082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082F00AtanDown ^ 2) 1 q11EdgeS005G036082F00AtanP1 q11EdgeS005G036082F00AtanP2 q11EdgeS005G036082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_babb1a98d03980af : q11EdgeS005G036082F00AtanP3 = N3.frac (384617206915102467226490348507473498628697097431963575223166321) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G036082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082F00AtanP3_exact : (q11EdgeS005G036082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G036082F00AtanP3 := by
  have hBridge1 : q11EdgeS005G036082F00AtanP3 = N3.frac (384617206915102467226490348507473498628697097431963575223166321) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_babb1a98d03980af
  have hBridge2 : q11EdgeS005G036082F00AtanP2 = N3.frac (528874311706115108503291176944518632389281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f62cb5bd4326ade1
  have hBridge3 : q11EdgeS005G036082F00AtanDown = N3.frac (26967340471) (1099511627776) := by simp only [q11EdgeS005G036082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26967340471 : Int) * (26967340471 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (727237452078834501841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G036082F00AtanDown * q11EdgeS005G036082F00AtanDown) = N3.frac (727237452078834501841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082F00AtanDown ^ 2) = (q11EdgeS005G036082F00AtanDown * q11EdgeS005G036082F00AtanDown) := pow_two q11EdgeS005G036082F00AtanDown
  have hBridge10 : (q11EdgeS005G036082F00AtanDown ^ 2) = N3.frac (727237452078834501841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (528874311706115108503291176944518632389281 : Int) * (727237452078834501841 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (384617206915102467226490348507473498628697097431963575223166321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G036082F00AtanP2 * (q11EdgeS005G036082F00AtanDown ^ 2)) = N3.frac (384617206915102467226490348507473498628697097431963575223166321) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (384617206915102467226490348507473498628697097431963575223166321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (384617206915102467226490348507473498628697097431963575223166321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082F00AtanP2 * (q11EdgeS005G036082F00AtanDown ^ 2)) = q11EdgeS005G036082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082F00AtanDown ^ 2) 2 q11EdgeS005G036082F00AtanP2 q11EdgeS005G036082F00AtanP3 q11EdgeS005G036082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_bb6502cc51681569 : q11EdgeS005G036082F00AtanP4 = N3.frac (279708037582617004491335271334437425643640322346119666105037295499429739318723696961) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G036082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082F00AtanP4_exact : (q11EdgeS005G036082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G036082F00AtanP4 := by
  have hBridge1 : q11EdgeS005G036082F00AtanP4 = N3.frac (279708037582617004491335271334437425643640322346119666105037295499429739318723696961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bb6502cc51681569
  have hBridge2 : q11EdgeS005G036082F00AtanP3 = N3.frac (384617206915102467226490348507473498628697097431963575223166321) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_babb1a98d03980af
  have hBridge3 : q11EdgeS005G036082F00AtanDown = N3.frac (26967340471) (1099511627776) := by simp only [q11EdgeS005G036082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26967340471 : Int) * (26967340471 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (727237452078834501841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G036082F00AtanDown * q11EdgeS005G036082F00AtanDown) = N3.frac (727237452078834501841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082F00AtanDown ^ 2) = (q11EdgeS005G036082F00AtanDown * q11EdgeS005G036082F00AtanDown) := pow_two q11EdgeS005G036082F00AtanDown
  have hBridge10 : (q11EdgeS005G036082F00AtanDown ^ 2) = N3.frac (727237452078834501841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (384617206915102467226490348507473498628697097431963575223166321 : Int) * (727237452078834501841 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (279708037582617004491335271334437425643640322346119666105037295499429739318723696961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G036082F00AtanP3 * (q11EdgeS005G036082F00AtanDown ^ 2)) = N3.frac (279708037582617004491335271334437425643640322346119666105037295499429739318723696961) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (279708037582617004491335271334437425643640322346119666105037295499429739318723696961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (279708037582617004491335271334437425643640322346119666105037295499429739318723696961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082F00AtanP3 * (q11EdgeS005G036082F00AtanDown ^ 2)) = q11EdgeS005G036082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082F00AtanDown ^ 2) 3 q11EdgeS005G036082F00AtanP3 q11EdgeS005G036082F00AtanP4 q11EdgeS005G036082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7a14af8fce9e2d39 : q11EdgeS005G036082F00AtanP5 = N3.frac (203414160577553273641900536233154988995083389786053591667255091400740219046596292068709856745842280605201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G036082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082F00AtanP5_exact : (q11EdgeS005G036082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G036082F00AtanP5 := by
  have hBridge1 : q11EdgeS005G036082F00AtanP5 = N3.frac (203414160577553273641900536233154988995083389786053591667255091400740219046596292068709856745842280605201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7a14af8fce9e2d39
  have hBridge2 : q11EdgeS005G036082F00AtanP4 = N3.frac (279708037582617004491335271334437425643640322346119666105037295499429739318723696961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bb6502cc51681569
  have hBridge3 : q11EdgeS005G036082F00AtanDown = N3.frac (26967340471) (1099511627776) := by simp only [q11EdgeS005G036082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26967340471 : Int) * (26967340471 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (727237452078834501841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G036082F00AtanDown * q11EdgeS005G036082F00AtanDown) = N3.frac (727237452078834501841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082F00AtanDown ^ 2) = (q11EdgeS005G036082F00AtanDown * q11EdgeS005G036082F00AtanDown) := pow_two q11EdgeS005G036082F00AtanDown
  have hBridge10 : (q11EdgeS005G036082F00AtanDown ^ 2) = N3.frac (727237452078834501841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (279708037582617004491335271334437425643640322346119666105037295499429739318723696961 : Int) * (727237452078834501841 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (203414160577553273641900536233154988995083389786053591667255091400740219046596292068709856745842280605201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G036082F00AtanP4 * (q11EdgeS005G036082F00AtanDown ^ 2)) = N3.frac (203414160577553273641900536233154988995083389786053591667255091400740219046596292068709856745842280605201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (203414160577553273641900536233154988995083389786053591667255091400740219046596292068709856745842280605201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (203414160577553273641900536233154988995083389786053591667255091400740219046596292068709856745842280605201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082F00AtanP4 * (q11EdgeS005G036082F00AtanDown ^ 2)) = q11EdgeS005G036082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082F00AtanDown ^ 2) 4 q11EdgeS005G036082F00AtanP4 q11EdgeS005G036082F00AtanP5 q11EdgeS005G036082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_643539ed4f6fbbda : q11EdgeS005G036082F00AtanP6 = N3.frac (147930395855174745134131099581831296716284029100703675371580186972718311575816834783888003799005832641320342727318356828675041) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G036082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082F00AtanP6_exact : (q11EdgeS005G036082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G036082F00AtanP6 := by
  have hBridge1 : q11EdgeS005G036082F00AtanP6 = N3.frac (147930395855174745134131099581831296716284029100703675371580186972718311575816834783888003799005832641320342727318356828675041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_643539ed4f6fbbda
  have hBridge2 : q11EdgeS005G036082F00AtanP5 = N3.frac (203414160577553273641900536233154988995083389786053591667255091400740219046596292068709856745842280605201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7a14af8fce9e2d39
  have hBridge3 : q11EdgeS005G036082F00AtanDown = N3.frac (26967340471) (1099511627776) := by simp only [q11EdgeS005G036082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26967340471 : Int) * (26967340471 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (727237452078834501841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G036082F00AtanDown * q11EdgeS005G036082F00AtanDown) = N3.frac (727237452078834501841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082F00AtanDown ^ 2) = (q11EdgeS005G036082F00AtanDown * q11EdgeS005G036082F00AtanDown) := pow_two q11EdgeS005G036082F00AtanDown
  have hBridge10 : (q11EdgeS005G036082F00AtanDown ^ 2) = N3.frac (727237452078834501841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (203414160577553273641900536233154988995083389786053591667255091400740219046596292068709856745842280605201 : Int) * (727237452078834501841 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (147930395855174745134131099581831296716284029100703675371580186972718311575816834783888003799005832641320342727318356828675041 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G036082F00AtanP5 * (q11EdgeS005G036082F00AtanDown ^ 2)) = N3.frac (147930395855174745134131099581831296716284029100703675371580186972718311575816834783888003799005832641320342727318356828675041) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (147930395855174745134131099581831296716284029100703675371580186972718311575816834783888003799005832641320342727318356828675041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (147930395855174745134131099581831296716284029100703675371580186972718311575816834783888003799005832641320342727318356828675041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082F00AtanP5 * (q11EdgeS005G036082F00AtanDown ^ 2)) = q11EdgeS005G036082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082F00AtanDown ^ 2) 5 q11EdgeS005G036082F00AtanP5 q11EdgeS005G036082F00AtanP6 q11EdgeS005G036082F00AtanP5_exact hBridge19
def q11EdgeS005G036082F00AtanSeries : QI := ⟨((3791364739077957225345396144927731282783729206446007110829456230461389859364772801098891840416440180929038672565066771800389510182582577472937134403867445694449 : Rat) / (45045 * 2 ^ 520)), ((3791364739218576388822025790192996920595245436689900566774123843971540135969923041225870137906483669218439766485772874872015854684678631228362208405504794947599 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G036082F00AtanShifted : QI := ⟨((7198051145403074903923926386237556528941741512414015247916271939486432667697181284712479158955877419115925038017590019410143341407105168221780107917251197767056976403841319713 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1439610229083297078479778144728086052780787497943908475125716135449350053450024274280037120049501388606878920937935417846988814244620852854037840621390474068857461155863376531 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS005G036082F00AtanPositive : QI := ⟨((3192664366608802307514815580844993638605099064842476836451840329885173377386916056241684069490476081690456444261635201035057028847325566227382913774332514759839522790565825901 : Rat) / (859165191650390625 * 2 ^ 520)), ((15963321833057422026122767181594182783255063366464710911877309707668189413208657797734071962173534215033110238634673251379516719395889898884628759721918450141471535090936413407 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G036082F00AtanValue : QI := ⟨((595180476965 : Rat) / 549755813888), ((297590238483 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_90ac5afd7165ede7 : q11EdgeS005G036082F00AtanSeries.lo = N3.frac (3791364739077957225345396144927731282783729206446007110829456230461389859364772801098891840416440180929038672565066771800389510182582577472937134403867445694449) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G036082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_31aa9550a697599e : q11EdgeS005G036082F00AtanSeries.hi = N3.frac (3791364739218576388822025790192996920595245436689900566774123843971540135969923041225870137906483669218439766485772874872015854684678631228362208405504794947599) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G036082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082F00AtanSeries_exact : atser q11EdgeS005G036082F00AtanRatio = q11EdgeS005G036082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G036082F00AtanRatio q11EdgeS005G036082F00AtanDown q11EdgeS005G036082F00AtanUp q11EdgeS005G036082F00AtanH0 q11EdgeS005G036082F00AtanP6 q11EdgeS005G036082F00AtanSeries
    q11EdgeS005G036082F00AtanDown_exact q11EdgeS005G036082F00AtanUp_exact q11EdgeS005G036082F00AtanH0_exact q11EdgeS005G036082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082F00AtanDown = N3.frac (26967340471) (1099511627776) := by simp only [q11EdgeS005G036082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G036082F00AtanUp = N3.frac (3370917559) (137438953472) := by simp only [q11EdgeS005G036082F00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G036082F00AtanH0 = N3.frac (8945702332775980746273821442435520611113733998839743905676247123412333565361792785615122060575780148378257802529229499836693) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dcf386093292c97c
  have hBridge7 : q11EdgeS005G036082F00AtanP6 = N3.frac (147930395855174745134131099581831296716284029100703675371580186972718311575816834783888003799005832641320342727318356828675041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_643539ed4f6fbbda
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (26967340471 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G036082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (26967340471 : Int) * (8945702332775980746273821442435520611113733998839743905676247123412333565361792785615122060575780148378257802529229499836693 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (241241800560188815355706807432419011784042051250839692870818665674594754577732798344634507773770149557759376654618016851393139029702403 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G036082F00AtanDown * q11EdgeS005G036082F00AtanH0) = N3.frac (241241800560188815355706807432419011784042051250839692870818665674594754577732798344634507773770149557759376654618016851393139029702403) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (26967340471 : Int) * (147930395855174745134131099581831296716284029100703675371580186972718311575816834783888003799005832641320342727318356828675041 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3989289351036304559232763925172850304231455702698347959426460339371133496641313113550663503580331740153330905306002841407147646466884311 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G036082F00AtanDown * q11EdgeS005G036082F00AtanP6) = N3.frac (3989289351036304559232763925172850304231455702698347959426460339371133496641313113550663503580331740153330905306002841407147646466884311) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (3989289351036304559232763925172850304231455702698347959426460339371133496641313113550663503580331740153330905306002841407147646466884311 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (3989289351036304559232763925172850304231455702698347959426460339371133496641313113550663503580331740153330905306002841407147646466884311 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G036082F00AtanDown * q11EdgeS005G036082F00AtanP6) / (13 : Rat)) = N3.frac (3989289351036304559232763925172850304231455702698347959426460339371133496641313113550663503580331740153330905306002841407147646466884311) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((241241800560188815355706807432419011784042051250839692870818665674594754577732798344634507773770149557759376654618016851393139029702403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (3989289351036304559232763925172850304231455702698347959426460339371133496641313113550663503580331740153330905306002841407147646466884311 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3791364739077957225345396144927731282783729206446007110829456230461389859364772801098891840416440180929038672565066771800389510182582577472937134403867445694449 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G036082F00AtanDown * q11EdgeS005G036082F00AtanH0) - ((q11EdgeS005G036082F00AtanDown * q11EdgeS005G036082F00AtanP6) / (13 : Rat))) = N3.frac (3791364739077957225345396144927731282783729206446007110829456230461389859364772801098891840416440180929038672565066771800389510182582577472937134403867445694449) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((241241800560188815355706807432419011784042051250839692870818665674594754577732798344634507773770149557759376654618016851393139029702403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (3989289351036304559232763925172850304231455702698347959426460339371133496641313113550663503580331740153330905306002841407147646466884311 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3791364739077957225373041920130412873379212260447454963437780218481089410723598171250733795548164480805944770644878470759652093356353177163888667593882953969679 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G036082F00AtanDown * q11EdgeS005G036082F00AtanH0) + ((q11EdgeS005G036082F00AtanDown * q11EdgeS005G036082F00AtanP6) / (13 : Rat))) = N3.frac (3791364739077957225373041920130412873379212260447454963437780218481089410723598171250733795548164480805944770644878470759652093356353177163888667593882953969679) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((3370917559 : Int) * 1099511627776 - (26967340471 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G036082F00AtanUp - q11EdgeS005G036082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((3791364739077957225373041920130412873379212260447454963437780218481089410723598171250733795548164480805944770644878470759652093356353177163888667593882953969679 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3791364739218576388822025790192996920595245436689900566774123843971540135969923041225870137906483669218439766485772874872015854684678631228362208405504794947599 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G036082F00AtanDown * q11EdgeS005G036082F00AtanH0) + ((q11EdgeS005G036082F00AtanDown * q11EdgeS005G036082F00AtanP6) / (13 : Rat))) + (q11EdgeS005G036082F00AtanUp - q11EdgeS005G036082F00AtanDown)) = N3.frac (3791364739218576388822025790192996920595245436689900566774123843971540135969923041225870137906483669218439766485772874872015854684678631228362208405504794947599) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G036082F00AtanSeries.lo = N3.frac (3791364739077957225345396144927731282783729206446007110829456230461389859364772801098891840416440180929038672565066771800389510182582577472937134403867445694449) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_90ac5afd7165ede7
  have hBridge52 : q11EdgeS005G036082F00AtanSeries.hi = N3.frac (3791364739218576388822025790192996920595245436689900566774123843971540135969923041225870137906483669218439766485772874872015854684678631228362208405504794947599) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_31aa9550a697599e
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (3791364739077957225345396144927731282783729206446007110829456230461389859364772801098891840416440180929038672565066771800389510182582577472937134403867445694449 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3791364739077957225345396144927731282783729206446007110829456230461389859364772801098891840416440180929038672565066771800389510182582577472937134403867445694449 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G036082F00AtanDown * q11EdgeS005G036082F00AtanH0) - ((q11EdgeS005G036082F00AtanDown * q11EdgeS005G036082F00AtanP6) / (13 : Rat))) = q11EdgeS005G036082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (3791364739218576388822025790192996920595245436689900566774123843971540135969923041225870137906483669218439766485772874872015854684678631228362208405504794947599 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3791364739218576388822025790192996920595245436689900566774123843971540135969923041225870137906483669218439766485772874872015854684678631228362208405504794947599 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G036082F00AtanDown * q11EdgeS005G036082F00AtanH0) + ((q11EdgeS005G036082F00AtanDown * q11EdgeS005G036082F00AtanP6) / (13 : Rat))) + (q11EdgeS005G036082F00AtanUp - q11EdgeS005G036082F00AtanDown)) = q11EdgeS005G036082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_7848582c366291a2 : q11EdgeS005G036082F00AtanShifted.lo = N3.frac (7198051145403074903923926386237556528941741512414015247916271939486432667697181284712479158955877419115925038017590019410143341407105168221780107917251197767056976403841319713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G036082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bd546366c0403e71 : q11EdgeS005G036082F00AtanShifted.hi = N3.frac (1439610229083297078479778144728086052780787497943908475125716135449350053450024274280037120049501388606878920937935417846988814244620852854037840621390474068857461155863376531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G036082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082F00AtanShifted_exact : atanS q11EdgeS005G036082F00AtanReduced = q11EdgeS005G036082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G036082F00AtanReduced q11EdgeS005G036082F00AtanRatio q11EdgeS005G036082F00AtanIndex q11EdgeS005G036082F00AtanSeries q11EdgeS005G036082F00AtanShifted
    q11EdgeS005G036082F00AtanIndex_exact q11EdgeS005G036082F00AtanRatio_exact q11EdgeS005G036082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G036082F00AtanSeries.lo = N3.frac (3791364739077957225345396144927731282783729206446007110829456230461389859364772801098891840416440180929038672565066771800389510182582577472937134403867445694449) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_90ac5afd7165ede7
  have hBridge9 : q11EdgeS005G036082F00AtanSeries.hi = N3.frac (3791364739218576388822025790192996920595245436689900566774123843971540135969923041225870137906483669218439766485772874872015854684678631228362208405504794947599) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_31aa9550a697599e
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3791364739077957225345396144927731282783729206446007110829456230461389859364772801098891840416440180929038672565066771800389510182582577472937134403867445694449 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (7198051145403074903923926386237556528941741512414015247916271939486432667697181284712479158955877419115925038017590019410143341407105168221780107917251197767056976403841319713 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G036082F00AtanSeries.lo) = N3.frac (7198051145403074903923926386237556528941741512414015247916271939486432667697181284712479158955877419115925038017590019410143341407105168221780107917251197767056976403841319713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3791364739218576388822025790192996920595245436689900566774123843971540135969923041225870137906483669218439766485772874872015854684678631228362208405504794947599 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1439610229083297078479778144728086052780787497943908475125716135449350053450024274280037120049501388606878920937935417846988814244620852854037840621390474068857461155863376531 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G036082F00AtanSeries.hi) = N3.frac (1439610229083297078479778144728086052780787497943908475125716135449350053450024274280037120049501388606878920937935417846988814244620852854037840621390474068857461155863376531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G036082F00AtanShifted.lo = N3.frac (7198051145403074903923926386237556528941741512414015247916271939486432667697181284712479158955877419115925038017590019410143341407105168221780107917251197767056976403841319713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7848582c366291a2
  have hBridge21 : q11EdgeS005G036082F00AtanShifted.hi = N3.frac (1439610229083297078479778144728086052780787497943908475125716135449350053450024274280037120049501388606878920937935417846988814244620852854037840621390474068857461155863376531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bd546366c0403e71
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (7198051145403074903923926386237556528941741512414015247916271939486432667697181284712479158955877419115925038017590019410143341407105168221780107917251197767056976403841319713 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (7198051145403074903923926386237556528941741512414015247916271939486432667697181284712479158955877419115925038017590019410143341407105168221780107917251197767056976403841319713 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G036082F00AtanSeries.lo) = q11EdgeS005G036082F00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1439610229083297078479778144728086052780787497943908475125716135449350053450024274280037120049501388606878920937935417846988814244620852854037840621390474068857461155863376531 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1439610229083297078479778144728086052780787497943908475125716135449350053450024274280037120049501388606878920937935417846988814244620852854037840621390474068857461155863376531 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G036082F00AtanSeries.hi) = q11EdgeS005G036082F00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G036082F00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_460ce834d1f9cd6d : q11EdgeS005G036082F00AtanPositive.lo = N3.frac (3192664366608802307514815580844993638605099064842476836451840329885173377386916056241684069490476081690456444261635201035057028847325566227382913774332514759839522790565825901) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G036082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b01a57f6d6037f71 : q11EdgeS005G036082F00AtanPositive.hi = N3.frac (15963321833057422026122767181594182783255063366464710911877309707668189413208657797734071962173534215033110238634673251379516719395889898884628759721918450141471535090936413407) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G036082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082F00AtanPositive_exact : atanP q11EdgeS005G036082F00AtanMagnitude = q11EdgeS005G036082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G036082F00AtanMagnitude q11EdgeS005G036082F00AtanReduced q11EdgeS005G036082F00AtanShifted q11EdgeS005G036082F00AtanPositive
    q11EdgeS005G036082F00AtanReduced_exact q11EdgeS005G036082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082F00AtanMagnitude = N3.frac (35768687854266102316347) (18994566708350000000000) := by simp only [q11EdgeS005G036082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (18994566708350000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 18994566708350000000000 < (35768687854266102316347 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G036082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G036082F00AtanShifted.lo = N3.frac (7198051145403074903923926386237556528941741512414015247916271939486432667697181284712479158955877419115925038017590019410143341407105168221780107917251197767056976403841319713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7848582c366291a2
  have hBridge24 : q11EdgeS005G036082F00AtanShifted.hi = N3.frac (1439610229083297078479778144728086052780787497943908475125716135449350053450024274280037120049501388606878920937935417846988814244620852854037840621390474068857461155863376531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bd546366c0403e71
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) - (1439610229083297078479778144728086052780787497943908475125716135449350053450024274280037120049501388606878920937935417846988814244620852854037840621390474068857461155863376531 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (3192664366608802307514815580844993638605099064842476836451840329885173377386916056241684069490476081690456444261635201035057028847325566227382913774332514759839522790565825901 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G036082F00AtanShifted.hi) = N3.frac (3192664366608802307514815580844993638605099064842476836451840329885173377386916056241684069490476081690456444261635201035057028847325566227382913774332514759839522790565825901) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (7198051145403074903923926386237556528941741512414015247916271939486432667697181284712479158955877419115925038017590019410143341407105168221780107917251197767056976403841319713 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (15963321833057422026122767181594182783255063366464710911877309707668189413208657797734071962173534215033110238634673251379516719395889898884628759721918450141471535090936413407 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G036082F00AtanShifted.lo) = N3.frac (15963321833057422026122767181594182783255063366464710911877309707668189413208657797734071962173534215033110238634673251379516719395889898884628759721918450141471535090936413407) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G036082F00AtanPositive.lo = N3.frac (3192664366608802307514815580844993638605099064842476836451840329885173377386916056241684069490476081690456444261635201035057028847325566227382913774332514759839522790565825901) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_460ce834d1f9cd6d
  have hBridge46 : q11EdgeS005G036082F00AtanPositive.hi = N3.frac (15963321833057422026122767181594182783255063366464710911877309707668189413208657797734071962173534215033110238634673251379516719395889898884628759721918450141471535090936413407) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b01a57f6d6037f71
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (3192664366608802307514815580844993638605099064842476836451840329885173377386916056241684069490476081690456444261635201035057028847325566227382913774332514759839522790565825901 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (3192664366608802307514815580844993638605099064842476836451840329885173377386916056241684069490476081690456444261635201035057028847325566227382913774332514759839522790565825901 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G036082F00AtanShifted.hi) = q11EdgeS005G036082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (15963321833057422026122767181594182783255063366464710911877309707668189413208657797734071962173534215033110238634673251379516719395889898884628759721918450141471535090936413407 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (15963321833057422026122767181594182783255063366464710911877309707668189413208657797734071962173534215033110238634673251379516719395889898884628759721918450141471535090936413407 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G036082F00AtanShifted.lo) = q11EdgeS005G036082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G036082F00AtanValue_exact : atanI q11EdgeS005G036082F00AtanArgument = q11EdgeS005G036082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G036082F00AtanArgument q11EdgeS005G036082F00AtanMagnitude q11EdgeS005G036082F00AtanPositive q11EdgeS005G036082F00AtanValue
    q11EdgeS005G036082F00AtanMagnitude_exact q11EdgeS005G036082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082F00AtanArgument = N3.frac (35768687854266102316347) (18994566708350000000000) := by simp only [q11EdgeS005G036082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (18994566708350000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 18994566708350000000000 ≤ (35768687854266102316347 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G036082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G036082F00AtanPositive.lo = N3.frac (3192664366608802307514815580844993638605099064842476836451840329885173377386916056241684069490476081690456444261635201035057028847325566227382913774332514759839522790565825901) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_460ce834d1f9cd6d
  have hBridge10 : q11EdgeS005G036082F00AtanPositive.hi = N3.frac (15963321833057422026122767181594182783255063366464710911877309707668189413208657797734071962173534215033110238634673251379516719395889898884628759721918450141471535090936413407) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b01a57f6d6037f71
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1190360953930 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (3192664366608802307514815580844993638605099064842476836451840329885173377386916056241684069490476081690456444261635201035057028847325566227382913774332514759839522790565825901 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1856943441356739159074328117796541714480200645421970281897321154355032920405799125780042847913927063627162684300282284601096438656579724474775662547684503994081172486331826176 rfl
  have hInt13 : (3192664366608802307514815580844993638605099064842476836451840329885173377386916056241684069490476081690456444261635201035057028847325566227382913774332514759839522790565825901 : Int) * 1099511627776 < ((1190360953930 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1092054157296895051620554480075442361751772173858226786948176039162774016775172180714295178262479991550071129430236583371107387765608426126968007957584334405918827513668173823 rfl
  have hBridge14 : (rdn q11EdgeS005G036082F00AtanPositive.lo) = N3.frac (1190360953930) 1099511627776 := root129_rdn_cert (1190360953930 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1190360953932 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (15963321833057422026122767181594182783255063366464710911877309707668189413208657797734071962173534215033110238634673251379516719395889898884628759721918450141471535090936413407 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9284717306956279933359520653583971853446446936509488028737774122589628424046886057567150323232474286813363183244913625761185613432777954344724023415046279805000089241839992831 rfl
  have hInt17 : (15963321833057422026122767181594182783255063366464710911877309707668189413208657797734071962173534215033110238634673251379516719395889898884628759721918450141471535090936413407 : Int) * 1099511627776 ≤ (1190360953932 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5460270686311891120114892335775948527713417159891497315489711844999406261857970474904539807649560989072805885407680714099833518678162798663994329111297912194999910758160007168 rfl
  have hBridge18 : (rup q11EdgeS005G036082F00AtanPositive.hi) = N3.frac (1190360953932) 1099511627776 := root129_rup_cert (1190360953932 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G036082F00AtanValue.lo = N3.frac (595180476965) (549755813888) := by simp only [q11EdgeS005G036082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G036082F00AtanValue.hi = N3.frac (297590238483) (274877906944) := by simp only [q11EdgeS005G036082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1190360953930 : Int) * 549755813888 = (595180476965 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G036082F00AtanPositive.lo) = q11EdgeS005G036082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1190360953932 : Int) * 274877906944 = (297590238483 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G036082F00AtanPositive.hi) = q11EdgeS005G036082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G036082F00 : EV := ⟨⟨((-526430498469 : Rat) / 1099511627776), ((-131607624577 : Rat) / 274877906944)⟩, ⟨((-1921459205923 : Rat) / 2199023255552), ((-480364801265 : Rat) / 549755813888)⟩, ⟨((595180476965 : Rat) / 549755813888), ((297590238483 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS005G036082F00AtU_exact : edge q11EdgeS005G036082F00U q11EdgeS005G036082Y = q11EdgeS005G036082F00 := by
  refine q11Edge082_exact q11EdgeS005G036082F00U q11EdgeS005G036082Y q11EdgeS005G036082F00LogArgument q11EdgeS005G036082F00AtanArgument q11EdgeS005G036082F00LogValue q11EdgeS005G036082F00AtanValue q11EdgeS005G036082F00
    q11EdgeS005G036082F00LogArgument_exact q11EdgeS005G036082F00AtanArgument_exact q11EdgeS005G036082F00LogValue_exact q11EdgeS005G036082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082F00U = N3.frac (250380814979862716214429) (679239036534770486605000) := by simp only [q11EdgeS005G036082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 679239036534770486605000 ≤ (250380814979862716214429 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G036082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (135847807306954097321 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 135847807306954097321 ≤ (26592393391690000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G036082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G036082F00LogValue.lo = N3.frac (-1921459205923) (1099511627776) := by simp only [q11EdgeS005G036082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G036082F00LogValue.hi = N3.frac (-480364801265) (274877906944) := by simp only [q11EdgeS005G036082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-1921459205923 : Int) * (2199023255552 : Int) = (-1921459205923 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082F00LogValue.lo) = N3.frac (-1921459205923) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-480364801265 : Int) * (549755813888 : Int) = (-480364801265 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082F00LogValue.hi) = N3.frac (-480364801265) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G036082F00AtanValue.lo = N3.frac (595180476965) (549755813888) := by simp only [q11EdgeS005G036082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G036082F00AtanValue.hi = N3.frac (297590238483) (274877906944) := by simp only [q11EdgeS005G036082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-1921459205923 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4120482461475 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082F00LogValue.lo) - (1 : Rat)) = N3.frac (-4120482461475) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (59746497496747794571970172315238400 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (250380814979862716214429 : Int) * (-4120482461475 : Int) * (59746497496747794571970172315238400 : Int) = (-41267590272573651098592391993264911 : Int) * 679239036534770486605000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G036082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082F00LogValue.lo) - (1 : Rat))) = N3.frac (-41267590272573651098592391993264911) (59746497496747794571970172315238400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (583461889616677681366896214016 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (26592393391690000000 : Int) * (595180476965 : Int) * (583461889616677681366896214016 : Int) = (123650573300835689589225390625 : Int) * 135847807306954097321 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G036082Y * q11EdgeS005G036082F00AtanValue.lo) = N3.frac (123650573300835689589225390625) (583461889616677681366896214016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (59746497496747794571970172315238400 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (583461889616677681366896214016 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (59746497496747794571970172315238400 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-41267590272573651098592391993264911 : Int) * 583461889616677681366896214016 + (123650573300835689589225390625 : Int) * 59746497496747794571970172315238400) * (59746497496747794571970172315238400 : Int) = (-28605771566568076484655711993264911 : Int) * 59746497496747794571970172315238400 * 583461889616677681366896214016 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G036082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G036082Y * q11EdgeS005G036082F00AtanValue.lo)) = N3.frac (-28605771566568076484655711993264911) (59746497496747794571970172315238400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-480364801265 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-1030120615153 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082F00LogValue.hi) - (1 : Rat)) = N3.frac (-1030120615153) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (373415609354673716074813576970240000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (250380814979862716214429 : Int) * (-1030120615153 : Int) * (373415609354673716074813576970240000 : Int) = (-257922439149565658534297068934642637 : Int) * 679239036534770486605000 * 549755813888 := by decide +kernel
  have hBridge67 : (q11EdgeS005G036082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082F00LogValue.hi) - (1 : Rat))) = N3.frac (-257922439149565658534297068934642637) (373415609354673716074813576970240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (291730944808338840683448107008 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (26592393391690000000 : Int) * (297590238483 : Int) * (291730944808338840683448107008 : Int) = (61825286650521721331298984375 : Int) * 135847807306954097321 * 274877906944 := by decide +kernel
  have hBridge72 : (q11EdgeS005G036082Y * q11EdgeS005G036082F00AtanValue.hi) = N3.frac (61825286650521721331298984375) (291730944808338840683448107008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (373415609354673716074813576970240000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (291730944808338840683448107008 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (373415609354673716074813576970240000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-257922439149565658534297068934642637 : Int) * 291730944808338840683448107008 + (61825286650521721331298984375 : Int) * 373415609354673716074813576970240000) * (373415609354673716074813576970240000 : Int) = (-178786072236897855230234368934642637 : Int) * 373415609354673716074813576970240000 * 291730944808338840683448107008 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G036082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G036082Y * q11EdgeS005G036082F00AtanValue.hi)) = N3.frac (-178786072236897855230234368934642637) (373415609354673716074813576970240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (59746497496747794571970172315238400 : Nat) := by decide +kernel
  have hInt79 : (-526430498469 : Int) * 59746497496747794571970172315238400 ≤ (-28605771566568076484655711993264911 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-28605771566568076484655711993264911 : Int) * 1099511627776 < ((-526430498469 : Int)+1) * 59746497496747794571970172315238400 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G036082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G036082Y * q11EdgeS005G036082F00AtanValue.lo))) = N3.frac (-526430498469) 1099511627776 := root129_rdn_cert (-526430498469 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (373415609354673716074813576970240000 : Nat) := by decide +kernel
  have hInt83 : ((-526430498308 : Int)-1) * 373415609354673716074813576970240000 < (-178786072236897855230234368934642637 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-178786072236897855230234368934642637 : Int) * 1099511627776 ≤ (-526430498308 : Int) * 373415609354673716074813576970240000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G036082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G036082Y * q11EdgeS005G036082F00AtanValue.hi))) = N3.frac (-526430498308) 1099511627776 := root129_rup_cert (-526430498308 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G036082F00.g.lo = N3.frac (-526430498469) (1099511627776) := by simp only [q11EdgeS005G036082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-526430498469 : Int) * 1099511627776 = (-526430498469 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G036082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G036082Y * q11EdgeS005G036082F00AtanValue.lo))) = q11EdgeS005G036082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G036082F00.g.hi = N3.frac (-131607624577) (274877906944) := by simp only [q11EdgeS005G036082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-526430498308 : Int) * 274877906944 = (-131607624577 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G036082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G036082Y * q11EdgeS005G036082F00AtanValue.hi))) = q11EdgeS005G036082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G036082F00.l.lo = N3.frac (-1921459205923) (2199023255552) := by simp only [q11EdgeS005G036082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-1921459205923 : Int) * 2199023255552 = (-1921459205923 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082F00LogValue.lo) = q11EdgeS005G036082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G036082F00.l.hi = N3.frac (-480364801265) (549755813888) := by simp only [q11EdgeS005G036082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-480364801265 : Int) * 549755813888 = (-480364801265 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082F00LogValue.hi) = q11EdgeS005G036082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G036082F00.a.lo = N3.frac (595180476965) (549755813888) := by simp only [q11EdgeS005G036082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (595180476965 : Int) * 549755813888 = (595180476965 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G036082F00AtanValue.lo = q11EdgeS005G036082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G036082F00.a.hi = N3.frac (297590238483) (274877906944) := by simp only [q11EdgeS005G036082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (297590238483 : Int) * 274877906944 = (297590238483 : Int) * 274877906944 := by decide +kernel
  have hBridge115 : q11EdgeS005G036082F00AtanValue.hi = q11EdgeS005G036082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G036082F00_exact : edge (q11EdgeS005G036082X + frequencyEdge 0) q11EdgeS005G036082Y = q11EdgeS005G036082F00 := by
  rw [q11EdgeS005G036082F00U_exact]
  exact q11EdgeS005G036082F00AtU_exact

end Li2Lean.P0.Q11Data
end
