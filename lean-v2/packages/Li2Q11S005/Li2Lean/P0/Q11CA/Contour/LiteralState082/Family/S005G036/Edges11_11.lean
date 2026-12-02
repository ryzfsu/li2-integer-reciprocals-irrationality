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

def q11EdgeS005G036082F02U : Rat := ((1608858888049403689424429 : Rat) / 679239036534770486605000)
def q11EdgeS005G036082F02LogArgument : Rat := ((2606105806313023623207435528978649437817301976041 : Rat) / 461365668752683275891641698903748484426025000000)
def q11EdgeS005G036082F02AtanArgument : Rat := ((1608858888049403689424429 : Rat) / 132961966958450000000000)
theorem q11EdgeS005G036082F02U_exact : q11EdgeS005G036082X + frequencyEdge 2 = q11EdgeS005G036082F02U := by
  have hBridge1 : q11EdgeS005G036082X = N3.frac (-89238703287522527088071) (679239036534770486605000) := by simp only [q11EdgeS005G036082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-89238703287522527088071 : Int) * 2 + (5 : Int) * 679239036534770486605000) * (679239036534770486605000 : Int) = (1608858888049403689424429 : Int) * 679239036534770486605000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G036082X + frequencyEdge 2) = N3.frac (1608858888049403689424429) (679239036534770486605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G036082F02U = N3.frac (1608858888049403689424429) (679239036534770486605000) := by simp only [q11EdgeS005G036082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1608858888049403689424429 : Int) * 679239036534770486605000 = (1608858888049403689424429 : Int) * 679239036534770486605000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G036082X + frequencyEdge 2) = q11EdgeS005G036082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G036082F02LogArgument_exact : q11EdgeS005G036082F02U ^ 2 + q11EdgeS005G036082Y ^ 2 = q11EdgeS005G036082F02LogArgument := by
  have hBridge1 : q11EdgeS005G036082F02U = N3.frac (1608858888049403689424429) (679239036534770486605000) := by simp only [q11EdgeS005G036082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (461365668752683275891641698903748484426025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1608858888049403689424429 : Int) * (1608858888049403689424429 : Int) * (461365668752683275891641698903748484426025000000 : Int) = (2588426921655563673663409126478649437817301976041 : Int) * 679239036534770486605000 * 679239036534770486605000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082F02U * q11EdgeS005G036082F02U) = N3.frac (2588426921655563673663409126478649437817301976041) (461365668752683275891641698903748484426025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082F02U ^ 2) = (q11EdgeS005G036082F02U * q11EdgeS005G036082F02U) := pow_two q11EdgeS005G036082F02U
  have hBridge8 : (q11EdgeS005G036082F02U ^ 2) = N3.frac (2588426921655563673663409126478649437817301976041) (461365668752683275891641698903748484426025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((2588426921655563673663409126478649437817301976041 : Int) * 18454626750107331035665667956149939377041 + (707155386298397981761056100000000000000 : Int) * 461365668752683275891641698903748484426025000000) * (461365668752683275891641698903748484426025000000 : Int) = (2606105806313023623207435528978649437817301976041 : Int) * 461365668752683275891641698903748484426025000000 * 18454626750107331035665667956149939377041 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G036082F02U ^ 2) + (q11EdgeS005G036082Y ^ 2)) = N3.frac (2606105806313023623207435528978649437817301976041) (461365668752683275891641698903748484426025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G036082F02LogArgument = N3.frac (2606105806313023623207435528978649437817301976041) (461365668752683275891641698903748484426025000000) := by simp only [q11EdgeS005G036082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (461365668752683275891641698903748484426025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (461365668752683275891641698903748484426025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2606105806313023623207435528978649437817301976041 : Int) * 461365668752683275891641698903748484426025000000 = (2606105806313023623207435528978649437817301976041 : Int) * 461365668752683275891641698903748484426025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G036082F02U ^ 2) + (q11EdgeS005G036082Y ^ 2)) = q11EdgeS005G036082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G036082F02AtanArgument_exact : q11EdgeS005G036082F02U / q11EdgeS005G036082Y = q11EdgeS005G036082F02AtanArgument := by
  have hBridge1 : q11EdgeS005G036082F02U = N3.frac (1608858888049403689424429) (679239036534770486605000) := by simp only [q11EdgeS005G036082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082Y = N3.frac (26592393391690000000) (135847807306954097321) := by simp only [q11EdgeS005G036082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (132961966958450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (26592393391690000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1608858888049403689424429 : Int) * 135847807306954097321 * (132961966958450000000000 : Int) = (1608858888049403689424429 : Int) * 679239036534770486605000 * (26592393391690000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082F02U / q11EdgeS005G036082Y) = N3.frac (1608858888049403689424429) (132961966958450000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G036082F02AtanArgument = N3.frac (1608858888049403689424429) (132961966958450000000000) := by simp only [q11EdgeS005G036082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (132961966958450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (132961966958450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1608858888049403689424429 : Int) * 132961966958450000000000 = (1608858888049403689424429 : Int) * 132961966958450000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G036082F02U / q11EdgeS005G036082Y) = q11EdgeS005G036082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G036082F02LogK : Int := 3
def q11EdgeS005G036082F02LogDown : Rat := ((388174152213 : Rat) / 549755813888)
def q11EdgeS005G036082F02LogUp : Rat := ((776348304427 : Rat) / 1099511627776)
def q11EdgeS005G036082F02LogY : Rat := ((-161581661675 : Rat) / 937929966101)
theorem q11EdgeS005G036082F02LogK_exact : logRed q11EdgeS005G036082F02LogArgument = q11EdgeS005G036082F02LogK := by
  have hBridge1 : q11EdgeS005G036082F02LogArgument = N3.frac (2606105806313023623207435528978649437817301976041) (461365668752683275891641698903748484426025000000) := by simp only [q11EdgeS005G036082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (461365668752683275891641698903748484426025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-12504647245563631440161238028760388539535598439 : Int) * 2606105806313023623207435528978649437817301976041 + (70634717751460359806258647143764770090489889447 : Int) * 461365668752683275891641698903748484426025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G036082F02LogArgument.num = (2606105806313023623207435528978649437817301976041 : Int) ∧ q11EdgeS005G036082F02LogArgument.den = (461365668752683275891641698903748484426025000000 : Nat) := N3.canonical hInt2 (-12504647245563631440161238028760388539535598439) (70634717751460359806258647143764770090489889447) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 160 ≤ 2606105806313023623207435528978649437817301976041 := by decide +kernel
  have hInt6 : (2606105806313023623207435528978649437817301976041 : Nat) < 2 ^ (160 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 2606105806313023623207435528978649437817301976041 = 160 := N3.log2 hInt5 hInt6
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
  have hInt21 : (2606105806313023623207435528978649437817301976041 : Int) * 1 * (1845462675010733103566566795614993937704100000000 : Int) = (2606105806313023623207435528978649437817301976041 : Int) * 461365668752683275891641698903748484426025000000 * (4 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G036082F02LogArgument / pow2z (2 : Int)) = N3.frac (2606105806313023623207435528978649437817301976041) (1845462675010733103566566795614993937704100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (1845462675010733103566566795614993937704100000000 : Int) := by decide +kernel
  have hInt41 : (4 : Int) * 1845462675010733103566566795614993937704100000000 < (2606105806313023623207435528978649437817301976041 : Int) * 3 := by decide +kernel
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS005G036082F02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (160 : Int) - 158 = 2 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G036082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G036082F02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2606105806313023623207435528978649437817301976041 : Int) - (Nat.log2 461365668752683275891641698903748484426025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS005G036082F02LogArgument (2) he hBridge42
theorem q11EdgeS005G036082F02LogDown_exact : rdn (q11EdgeS005G036082F02LogArgument / pow2z q11EdgeS005G036082F02LogK) = q11EdgeS005G036082F02LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G036082F02LogK = pow2z (3 : Int) := by simp only [q11EdgeS005G036082F02LogK]
  have hBridge8 : pow2z q11EdgeS005G036082F02LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082F02LogArgument = N3.frac (2606105806313023623207435528978649437817301976041) (461365668752683275891641698903748484426025000000) := by simp only [q11EdgeS005G036082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (461365668752683275891641698903748484426025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3690925350021466207133133591229987875408200000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2606105806313023623207435528978649437817301976041 : Int) * 1 * (3690925350021466207133133591229987875408200000000 : Int) = (2606105806313023623207435528978649437817301976041 : Int) * 461365668752683275891641698903748484426025000000 * (8 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082F02LogArgument / pow2z q11EdgeS005G036082F02LogK) = N3.frac (2606105806313023623207435528978649437817301976041) (3690925350021466207133133591229987875408200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3690925350021466207133133591229987875408200000000 : Nat) := by decide +kernel
  have hInt17 : (776348304426 : Int) * 3690925350021466207133133591229987875408200000000 ≤ (2606105806313023623207435528978649437817301976041 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (2606105806313023623207435528978649437817301976041 : Int) * 1099511627776 < ((776348304426 : Int)+1) * 3690925350021466207133133591229987875408200000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G036082F02LogArgument / pow2z q11EdgeS005G036082F02LogK)) = N3.frac (776348304426) 1099511627776 := root129_rdn_cert (776348304426 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G036082F02LogDown = N3.frac (388174152213) (549755813888) := by simp only [q11EdgeS005G036082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (776348304426 : Int) * 549755813888 = (388174152213 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G036082F02LogArgument / pow2z q11EdgeS005G036082F02LogK)) = q11EdgeS005G036082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G036082F02LogUp_exact : rup (q11EdgeS005G036082F02LogArgument / pow2z q11EdgeS005G036082F02LogK) = q11EdgeS005G036082F02LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G036082F02LogK = pow2z (3 : Int) := by simp only [q11EdgeS005G036082F02LogK]
  have hBridge8 : pow2z q11EdgeS005G036082F02LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082F02LogArgument = N3.frac (2606105806313023623207435528978649437817301976041) (461365668752683275891641698903748484426025000000) := by simp only [q11EdgeS005G036082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (461365668752683275891641698903748484426025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3690925350021466207133133591229987875408200000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2606105806313023623207435528978649437817301976041 : Int) * 1 * (3690925350021466207133133591229987875408200000000 : Int) = (2606105806313023623207435528978649437817301976041 : Int) * 461365668752683275891641698903748484426025000000 * (8 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082F02LogArgument / pow2z q11EdgeS005G036082F02LogK) = N3.frac (2606105806313023623207435528978649437817301976041) (3690925350021466207133133591229987875408200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3690925350021466207133133591229987875408200000000 : Nat) := by decide +kernel
  have hInt17 : ((776348304427 : Int)-1) * 3690925350021466207133133591229987875408200000000 < (2606105806313023623207435528978649437817301976041 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (2606105806313023623207435528978649437817301976041 : Int) * 1099511627776 ≤ (776348304427 : Int) * 3690925350021466207133133591229987875408200000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G036082F02LogArgument / pow2z q11EdgeS005G036082F02LogK)) = N3.frac (776348304427) 1099511627776 := root129_rup_cert (776348304427 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G036082F02LogUp = N3.frac (776348304427) (1099511627776) := by simp only [q11EdgeS005G036082F02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (776348304427 : Int) * 1099511627776 = (776348304427 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G036082F02LogArgument / pow2z q11EdgeS005G036082F02LogK)) = q11EdgeS005G036082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G036082F02LogY_exact : logCoordinate q11EdgeS005G036082F02LogDown = q11EdgeS005G036082F02LogY := by
  have hBridge1 : q11EdgeS005G036082F02LogDown = N3.frac (388174152213) (549755813888) := by simp only [q11EdgeS005G036082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((388174152213 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-161581661675 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G036082F02LogDown - (1 : Rat)) = N3.frac (-161581661675) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((388174152213 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (937929966101 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G036082F02LogDown + (1 : Rat)) = N3.frac (937929966101) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (937929966101 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (937929966101 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-161581661675 : Int) * 549755813888 * (937929966101 : Int) = (-161581661675 : Int) * 549755813888 * (937929966101 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G036082F02LogDown - (1 : Rat)) / (q11EdgeS005G036082F02LogDown + (1 : Rat))) = N3.frac (-161581661675) (937929966101) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G036082F02LogDown = ((q11EdgeS005G036082F02LogDown - (1 : Rat)) / (q11EdgeS005G036082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G036082F02LogDown = N3.frac (-161581661675) (937929966101) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G036082F02LogY = N3.frac (-161581661675) (937929966101) := by simp only [q11EdgeS005G036082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (937929966101 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (937929966101 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-161581661675 : Int) * 937929966101 = (-161581661675 : Int) * 937929966101 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G036082F02LogDown = q11EdgeS005G036082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G036082F02LogH0 : Rat := ((52685609330152915364361526877129184771696015320770668094712036852496934447261280408632850384964625672004315902849728574724 : Rat) / 52160207327521605586772872196443611468594408521817420745999612794522405101005004639945834873506581839358655231977676989099)
def q11EdgeS005G036082F02LogH1 : Rat := ((20123688390350839324354310236403955037031252647592247237342149671428890621395499739251080733782433 : Rat) / 59292325770926687508643032713927734433149348487589429216182349624607807785218536457660825007271299)
def q11EdgeS005G036082F02LogH2 : Rat := ((68862240829585316568132657859175693545106958781945724407535158657277566624 : Rat) / 336998267017120379671644081487580792727925149042131807395752330509283567495)
def q11EdgeS005G036082F02LogH3 : Rat := ((78427023202107928888642417715154497262390365083199 : Rat) / 536308747192105156982944900911546698781506513209893)
def q11EdgeS005G036082F02LogH4 : Rat := ((9911816534919340574814836 : Rat) / 87091549509712077905077899)
def q11EdgeS005G036082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G036082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G036082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G036082F02LogP1 : Rat := ((26108633389654163805625 : Rat) / 879712621310223009142201)
def q11EdgeS005G036082F02LogP2 : Rat := ((681660737475364271276260292310839782781640625 : Rat) / 773894296092503834030223522238884125225839124401)
def q11EdgeS005G036082F02LogP3 : Rat := ((17797230290865576960153051457262924827898383595817914504631103515625 : Rat) / 680804579832566423579078952500163217632172018266932944233843091937946601)
def q11EdgeS005G036082F02LogP4 : Rat := ((464661361015457488229258233326894944837204383600537788183785343162862527565649566650390625 : Rat) / 598912381524511995036798310241694287203528772601913426426084339642503108941601378360210353608801)
def q11EdgeS005G036082F02LogP5 : Rat := ((12131673125090320966541249682292177116855933340869445000593447818225660629018965890522821349312729740142822265625 : Rat) / 526870781086076824108816890873167792612064732543610310565652654490125304050555602423695301752591735751097527595734111001)
def q11EdgeS005G036082F02LogP6 : Rat := ((316741406026103229087873244336204529712358148682111327721517693009425526043597666555665030184394843831004595798058447897434234619140625 : Rat) / 463494875920997308681747888600527547193340522772661447420021520556650738142246591245136501877137876029641287045621730686545634621311208327453201)
theorem q11EdgeS005G036082F02LogH6_exact : hsum (q11EdgeS005G036082F02LogY ^ 2) 6 0 = q11EdgeS005G036082F02LogH6 := by
  have hBridge1 : q11EdgeS005G036082F02LogY = N3.frac (-161581661675) (937929966101) := by simp only [q11EdgeS005G036082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (937929966101 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (937929966101 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (879712621310223009142201 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-161581661675 : Int) * (-161581661675 : Int) * (879712621310223009142201 : Int) = (26108633389654163805625 : Int) * 937929966101 * 937929966101 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082F02LogY * q11EdgeS005G036082F02LogY) = N3.frac (26108633389654163805625) (879712621310223009142201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082F02LogY ^ 2) = (q11EdgeS005G036082F02LogY * q11EdgeS005G036082F02LogY) := pow_two q11EdgeS005G036082F02LogY
  have hBridge8 : (q11EdgeS005G036082F02LogY ^ 2) = N3.frac (26108633389654163805625) (879712621310223009142201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082F02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G036082F02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G036082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G036082F02LogH5_exact : hsum (q11EdgeS005G036082F02LogY ^ 2) 5 1 = q11EdgeS005G036082F02LogH5 := by
  have hBridge1 : q11EdgeS005G036082F02LogY = N3.frac (-161581661675) (937929966101) := by simp only [q11EdgeS005G036082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (937929966101 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (937929966101 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (879712621310223009142201 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-161581661675 : Int) * (-161581661675 : Int) * (879712621310223009142201 : Int) = (26108633389654163805625 : Int) * 937929966101 * 937929966101 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082F02LogY * q11EdgeS005G036082F02LogY) = N3.frac (26108633389654163805625) (879712621310223009142201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082F02LogY ^ 2) = (q11EdgeS005G036082F02LogY * q11EdgeS005G036082F02LogY) := pow_two q11EdgeS005G036082F02LogY
  have hBridge8 : (q11EdgeS005G036082F02LogY ^ 2) = N3.frac (26108633389654163805625) (879712621310223009142201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082F02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G036082F02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G036082F02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G036082F02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (879712621310223009142201 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (26108633389654163805625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 879712621310223009142201 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G036082F02LogY ^ 2) * q11EdgeS005G036082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G036082F02LogY ^ 2) * q11EdgeS005G036082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G036082F02LogY ^ 2) * q11EdgeS005G036082F02LogH6)) = q11EdgeS005G036082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G036082F02LogY ^ 2) 5 0 q11EdgeS005G036082F02LogH6 q11EdgeS005G036082F02LogH5 q11EdgeS005G036082F02LogH6_exact hBridge32
theorem q11EdgeS005G036082F02LogH4_exact : hsum (q11EdgeS005G036082F02LogY ^ 2) 4 2 = q11EdgeS005G036082F02LogH4 := by
  have hBridge1 : q11EdgeS005G036082F02LogY = N3.frac (-161581661675) (937929966101) := by simp only [q11EdgeS005G036082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (937929966101 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (937929966101 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (879712621310223009142201 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-161581661675 : Int) * (-161581661675 : Int) * (879712621310223009142201 : Int) = (26108633389654163805625 : Int) * 937929966101 * 937929966101 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082F02LogY * q11EdgeS005G036082F02LogY) = N3.frac (26108633389654163805625) (879712621310223009142201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082F02LogY ^ 2) = (q11EdgeS005G036082F02LogY * q11EdgeS005G036082F02LogY) := pow_two q11EdgeS005G036082F02LogY
  have hBridge8 : (q11EdgeS005G036082F02LogY ^ 2) = N3.frac (26108633389654163805625) (879712621310223009142201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082F02LogH4 = N3.frac (9911816534919340574814836) (87091549509712077905077899) := by simp only [q11EdgeS005G036082F02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G036082F02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G036082F02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (879712621310223009142201 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9676838834412453100564211 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (26108633389654163805625 : Int) * (1 : Int) * (9676838834412453100564211 : Int) = (26108633389654163805625 : Int) * 879712621310223009142201 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G036082F02LogY ^ 2) * q11EdgeS005G036082F02LogH5) = N3.frac (26108633389654163805625) (9676838834412453100564211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9676838834412453100564211 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (87091549509712077905077899 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 9676838834412453100564211 + (26108633389654163805625 : Int) * 9) * (87091549509712077905077899 : Int) = (9911816534919340574814836 : Int) * 9 * 9676838834412453100564211 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G036082F02LogY ^ 2) * q11EdgeS005G036082F02LogH5)) = N3.frac (9911816534919340574814836) (87091549509712077905077899) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (87091549509712077905077899 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (87091549509712077905077899 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9911816534919340574814836 : Int) * 87091549509712077905077899 = (9911816534919340574814836 : Int) * 87091549509712077905077899 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G036082F02LogY ^ 2) * q11EdgeS005G036082F02LogH5)) = q11EdgeS005G036082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G036082F02LogY ^ 2) 4 1 q11EdgeS005G036082F02LogH5 q11EdgeS005G036082F02LogH4 q11EdgeS005G036082F02LogH5_exact hBridge32
theorem q11EdgeS005G036082F02LogH3_exact : hsum (q11EdgeS005G036082F02LogY ^ 2) 3 3 = q11EdgeS005G036082F02LogH3 := by
  have hBridge1 : q11EdgeS005G036082F02LogY = N3.frac (-161581661675) (937929966101) := by simp only [q11EdgeS005G036082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (937929966101 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (937929966101 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (879712621310223009142201 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-161581661675 : Int) * (-161581661675 : Int) * (879712621310223009142201 : Int) = (26108633389654163805625 : Int) * 937929966101 * 937929966101 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082F02LogY * q11EdgeS005G036082F02LogY) = N3.frac (26108633389654163805625) (879712621310223009142201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082F02LogY ^ 2) = (q11EdgeS005G036082F02LogY * q11EdgeS005G036082F02LogY) := pow_two q11EdgeS005G036082F02LogY
  have hBridge8 : (q11EdgeS005G036082F02LogY ^ 2) = N3.frac (26108633389654163805625) (879712621310223009142201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082F02LogH3 = N3.frac (78427023202107928888642417715154497262390365083199) (536308747192105156982944900911546698781506513209893) := by simp only [q11EdgeS005G036082F02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G036082F02LogH4 = N3.frac (9911816534919340574814836) (87091549509712077905077899) := by simp only [q11EdgeS005G036082F02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (879712621310223009142201 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (87091549509712077905077899 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (76615535313157879568992128701649528397358073315699 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (26108633389654163805625 : Int) * (9911816534919340574814836 : Int) * (76615535313157879568992128701649528397358073315699 : Int) = (258783984135721331378612716214995552147470252500 : Int) * 879712621310223009142201 * 87091549509712077905077899 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G036082F02LogY ^ 2) * q11EdgeS005G036082F02LogH4) = N3.frac (258783984135721331378612716214995552147470252500) (76615535313157879568992128701649528397358073315699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (76615535313157879568992128701649528397358073315699 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (536308747192105156982944900911546698781506513209893 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 76615535313157879568992128701649528397358073315699 + (258783984135721331378612716214995552147470252500 : Int) * 7) * (536308747192105156982944900911546698781506513209893 : Int) = (78427023202107928888642417715154497262390365083199 : Int) * 7 * 76615535313157879568992128701649528397358073315699 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G036082F02LogY ^ 2) * q11EdgeS005G036082F02LogH4)) = N3.frac (78427023202107928888642417715154497262390365083199) (536308747192105156982944900911546698781506513209893) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (536308747192105156982944900911546698781506513209893 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (536308747192105156982944900911546698781506513209893 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (78427023202107928888642417715154497262390365083199 : Int) * 536308747192105156982944900911546698781506513209893 = (78427023202107928888642417715154497262390365083199 : Int) * 536308747192105156982944900911546698781506513209893 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G036082F02LogY ^ 2) * q11EdgeS005G036082F02LogH4)) = q11EdgeS005G036082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G036082F02LogY ^ 2) 3 2 q11EdgeS005G036082F02LogH4 q11EdgeS005G036082F02LogH3 q11EdgeS005G036082F02LogH4_exact hBridge32
theorem q11EdgeS005G036082F02LogH2_exact : hsum (q11EdgeS005G036082F02LogY ^ 2) 2 4 = q11EdgeS005G036082F02LogH2 := by
  have hBridge1 : q11EdgeS005G036082F02LogY = N3.frac (-161581661675) (937929966101) := by simp only [q11EdgeS005G036082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (937929966101 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (937929966101 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (879712621310223009142201 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-161581661675 : Int) * (-161581661675 : Int) * (879712621310223009142201 : Int) = (26108633389654163805625 : Int) * 937929966101 * 937929966101 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082F02LogY * q11EdgeS005G036082F02LogY) = N3.frac (26108633389654163805625) (879712621310223009142201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082F02LogY ^ 2) = (q11EdgeS005G036082F02LogY * q11EdgeS005G036082F02LogY) := pow_two q11EdgeS005G036082F02LogY
  have hBridge8 : (q11EdgeS005G036082F02LogY ^ 2) = N3.frac (26108633389654163805625) (879712621310223009142201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082F02LogH2 = N3.frac (68862240829585316568132657859175693545106958781945724407535158657277566624) (336998267017120379671644081487580792727925149042131807395752330509283567495) := by simp only [q11EdgeS005G036082F02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G036082F02LogH3 = N3.frac (78427023202107928888642417715154497262390365083199) (536308747192105156982944900911546698781506513209893) := by simp only [q11EdgeS005G036082F02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (879712621310223009142201 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (536308747192105156982944900911546698781506513209893 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (67399653403424075934328816297516158545585029808426361479150466101856713499 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (26108633389654163805625 : Int) * (78427023202107928888642417715154497262390365083199 : Int) * (67399653403424075934328816297516158545585029808426361479150466101856713499 : Int) = (292517485232248126760768312331906999904385794703872585676938511084170625 : Int) * 879712621310223009142201 * 536308747192105156982944900911546698781506513209893 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G036082F02LogY ^ 2) * q11EdgeS005G036082F02LogH3) = N3.frac (292517485232248126760768312331906999904385794703872585676938511084170625) (67399653403424075934328816297516158545585029808426361479150466101856713499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (67399653403424075934328816297516158545585029808426361479150466101856713499 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (336998267017120379671644081487580792727925149042131807395752330509283567495 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 67399653403424075934328816297516158545585029808426361479150466101856713499 + (292517485232248126760768312331906999904385794703872585676938511084170625 : Int) * 5) * (336998267017120379671644081487580792727925149042131807395752330509283567495 : Int) = (68862240829585316568132657859175693545106958781945724407535158657277566624 : Int) * 5 * 67399653403424075934328816297516158545585029808426361479150466101856713499 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G036082F02LogY ^ 2) * q11EdgeS005G036082F02LogH3)) = N3.frac (68862240829585316568132657859175693545106958781945724407535158657277566624) (336998267017120379671644081487580792727925149042131807395752330509283567495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (336998267017120379671644081487580792727925149042131807395752330509283567495 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (336998267017120379671644081487580792727925149042131807395752330509283567495 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (68862240829585316568132657859175693545106958781945724407535158657277566624 : Int) * 336998267017120379671644081487580792727925149042131807395752330509283567495 = (68862240829585316568132657859175693545106958781945724407535158657277566624 : Int) * 336998267017120379671644081487580792727925149042131807395752330509283567495 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G036082F02LogY ^ 2) * q11EdgeS005G036082F02LogH3)) = q11EdgeS005G036082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G036082F02LogY ^ 2) 2 3 q11EdgeS005G036082F02LogH3 q11EdgeS005G036082F02LogH2 q11EdgeS005G036082F02LogH3_exact hBridge32
theorem q11EdgeS005G036082F02LogH1_exact : hsum (q11EdgeS005G036082F02LogY ^ 2) 1 5 = q11EdgeS005G036082F02LogH1 := by
  have hBridge1 : q11EdgeS005G036082F02LogY = N3.frac (-161581661675) (937929966101) := by simp only [q11EdgeS005G036082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (937929966101 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (937929966101 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (879712621310223009142201 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-161581661675 : Int) * (-161581661675 : Int) * (879712621310223009142201 : Int) = (26108633389654163805625 : Int) * 937929966101 * 937929966101 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082F02LogY * q11EdgeS005G036082F02LogY) = N3.frac (26108633389654163805625) (879712621310223009142201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082F02LogY ^ 2) = (q11EdgeS005G036082F02LogY * q11EdgeS005G036082F02LogY) := pow_two q11EdgeS005G036082F02LogY
  have hBridge8 : (q11EdgeS005G036082F02LogY ^ 2) = N3.frac (26108633389654163805625) (879712621310223009142201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082F02LogH1 = N3.frac (20123688390350839324354310236403955037031252647592247237342149671428890621395499739251080733782433) (59292325770926687508643032713927734433149348487589429216182349624607807785218536457660825007271299) := by simp only [q11EdgeS005G036082F02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G036082F02LogH2 = N3.frac (68862240829585316568132657859175693545106958781945724407535158657277566624) (336998267017120379671644081487580792727925149042131807395752330509283567495) := by simp only [q11EdgeS005G036082F02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (879712621310223009142201 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (336998267017120379671644081487580792727925149042131807395752330509283567495 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (59292325770926687508643032713927734433149348487589429216182349624607807785218536457660825007271299 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (26108633389654163805625 : Int) * (68862240829585316568132657859175693545106958781945724407535158657277566624 : Int) * (59292325770926687508643032713927734433149348487589429216182349624607807785218536457660825007271299 : Int) = (359579800041943488139965998428043559314803151729104165281366463226288026322654253364139064692000 : Int) * 879712621310223009142201 * 336998267017120379671644081487580792727925149042131807395752330509283567495 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G036082F02LogY ^ 2) * q11EdgeS005G036082F02LogH2) = N3.frac (359579800041943488139965998428043559314803151729104165281366463226288026322654253364139064692000) (59292325770926687508643032713927734433149348487589429216182349624607807785218536457660825007271299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (59292325770926687508643032713927734433149348487589429216182349624607807785218536457660825007271299 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (59292325770926687508643032713927734433149348487589429216182349624607807785218536457660825007271299 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 59292325770926687508643032713927734433149348487589429216182349624607807785218536457660825007271299 + (359579800041943488139965998428043559314803151729104165281366463226288026322654253364139064692000 : Int) * 3) * (59292325770926687508643032713927734433149348487589429216182349624607807785218536457660825007271299 : Int) = (20123688390350839324354310236403955037031252647592247237342149671428890621395499739251080733782433 : Int) * 3 * 59292325770926687508643032713927734433149348487589429216182349624607807785218536457660825007271299 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G036082F02LogY ^ 2) * q11EdgeS005G036082F02LogH2)) = N3.frac (20123688390350839324354310236403955037031252647592247237342149671428890621395499739251080733782433) (59292325770926687508643032713927734433149348487589429216182349624607807785218536457660825007271299) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (59292325770926687508643032713927734433149348487589429216182349624607807785218536457660825007271299 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (59292325770926687508643032713927734433149348487589429216182349624607807785218536457660825007271299 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (20123688390350839324354310236403955037031252647592247237342149671428890621395499739251080733782433 : Int) * 59292325770926687508643032713927734433149348487589429216182349624607807785218536457660825007271299 = (20123688390350839324354310236403955037031252647592247237342149671428890621395499739251080733782433 : Int) * 59292325770926687508643032713927734433149348487589429216182349624607807785218536457660825007271299 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G036082F02LogY ^ 2) * q11EdgeS005G036082F02LogH2)) = q11EdgeS005G036082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G036082F02LogY ^ 2) 1 4 q11EdgeS005G036082F02LogH2 q11EdgeS005G036082F02LogH1 q11EdgeS005G036082F02LogH2_exact hBridge32
theorem q11EdgeS005G036082F02LogH0_exact : hsum (q11EdgeS005G036082F02LogY ^ 2) 0 6 = q11EdgeS005G036082F02LogH0 := by
  have hBridge1 : q11EdgeS005G036082F02LogY = N3.frac (-161581661675) (937929966101) := by simp only [q11EdgeS005G036082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (937929966101 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (937929966101 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (879712621310223009142201 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-161581661675 : Int) * (-161581661675 : Int) * (879712621310223009142201 : Int) = (26108633389654163805625 : Int) * 937929966101 * 937929966101 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082F02LogY * q11EdgeS005G036082F02LogY) = N3.frac (26108633389654163805625) (879712621310223009142201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082F02LogY ^ 2) = (q11EdgeS005G036082F02LogY * q11EdgeS005G036082F02LogY) := pow_two q11EdgeS005G036082F02LogY
  have hBridge8 : (q11EdgeS005G036082F02LogY ^ 2) = N3.frac (26108633389654163805625) (879712621310223009142201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082F02LogH0 = N3.frac (52685609330152915364361526877129184771696015320770668094712036852496934447261280408632850384964625672004315902849728574724) (52160207327521605586772872196443611468594408521817420745999612794522405101005004639945834873506581839358655231977676989099) := by simp only [q11EdgeS005G036082F02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G036082F02LogH1 = N3.frac (20123688390350839324354310236403955037031252647592247237342149671428890621395499739251080733782433) (59292325770926687508643032713927734433149348487589429216182349624607807785218536457660825007271299) := by simp only [q11EdgeS005G036082F02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (879712621310223009142201 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (59292325770926687508643032713927734433149348487589429216182349624607807785218536457660825007271299 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (52160207327521605586772872196443611468594408521817420745999612794522405101005004639945834873506581839358655231977676989099 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (26108633389654163805625 : Int) * (20123688390350839324354310236403955037031252647592247237342149671428890621395499739251080733782433 : Int) * (52160207327521605586772872196443611468594408521817420745999612794522405101005004639945834873506581839358655231977676989099 : Int) = (525402002631309777588654680685573303101606798953247348712424057974529346256275768687015511458043832645660670872051585625 : Int) * 879712621310223009142201 * 59292325770926687508643032713927734433149348487589429216182349624607807785218536457660825007271299 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G036082F02LogY ^ 2) * q11EdgeS005G036082F02LogH1) = N3.frac (525402002631309777588654680685573303101606798953247348712424057974529346256275768687015511458043832645660670872051585625) (52160207327521605586772872196443611468594408521817420745999612794522405101005004639945834873506581839358655231977676989099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (52160207327521605586772872196443611468594408521817420745999612794522405101005004639945834873506581839358655231977676989099 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (52160207327521605586772872196443611468594408521817420745999612794522405101005004639945834873506581839358655231977676989099 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 52160207327521605586772872196443611468594408521817420745999612794522405101005004639945834873506581839358655231977676989099 + (525402002631309777588654680685573303101606798953247348712424057974529346256275768687015511458043832645660670872051585625 : Int) * 1) * (52160207327521605586772872196443611468594408521817420745999612794522405101005004639945834873506581839358655231977676989099 : Int) = (52685609330152915364361526877129184771696015320770668094712036852496934447261280408632850384964625672004315902849728574724 : Int) * 1 * 52160207327521605586772872196443611468594408521817420745999612794522405101005004639945834873506581839358655231977676989099 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G036082F02LogY ^ 2) * q11EdgeS005G036082F02LogH1)) = N3.frac (52685609330152915364361526877129184771696015320770668094712036852496934447261280408632850384964625672004315902849728574724) (52160207327521605586772872196443611468594408521817420745999612794522405101005004639945834873506581839358655231977676989099) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (52160207327521605586772872196443611468594408521817420745999612794522405101005004639945834873506581839358655231977676989099 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (52160207327521605586772872196443611468594408521817420745999612794522405101005004639945834873506581839358655231977676989099 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (52685609330152915364361526877129184771696015320770668094712036852496934447261280408632850384964625672004315902849728574724 : Int) * 52160207327521605586772872196443611468594408521817420745999612794522405101005004639945834873506581839358655231977676989099 = (52685609330152915364361526877129184771696015320770668094712036852496934447261280408632850384964625672004315902849728574724 : Int) * 52160207327521605586772872196443611468594408521817420745999612794522405101005004639945834873506581839358655231977676989099 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G036082F02LogY ^ 2) * q11EdgeS005G036082F02LogH1)) = q11EdgeS005G036082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G036082F02LogY ^ 2) 0 5 q11EdgeS005G036082F02LogH1 q11EdgeS005G036082F02LogH0 q11EdgeS005G036082F02LogH1_exact hBridge32
theorem q11EdgeS005G036082F02LogP0_exact : (q11EdgeS005G036082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G036082F02LogP0 := by
  have hBridge1 : q11EdgeS005G036082F02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G036082F02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G036082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G036082F02LogP1_exact : (q11EdgeS005G036082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G036082F02LogP1 := by
  have hBridge1 : q11EdgeS005G036082F02LogP1 = N3.frac (26108633389654163805625) (879712621310223009142201) := by simp only [q11EdgeS005G036082F02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082F02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G036082F02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082F02LogY = N3.frac (-161581661675) (937929966101) := by simp only [q11EdgeS005G036082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (937929966101 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (937929966101 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (879712621310223009142201 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-161581661675 : Int) * (-161581661675 : Int) * (879712621310223009142201 : Int) = (26108633389654163805625 : Int) * 937929966101 * 937929966101 := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082F02LogY * q11EdgeS005G036082F02LogY) = N3.frac (26108633389654163805625) (879712621310223009142201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082F02LogY ^ 2) = (q11EdgeS005G036082F02LogY * q11EdgeS005G036082F02LogY) := pow_two q11EdgeS005G036082F02LogY
  have hBridge10 : (q11EdgeS005G036082F02LogY ^ 2) = N3.frac (26108633389654163805625) (879712621310223009142201) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (879712621310223009142201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (879712621310223009142201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (26108633389654163805625 : Int) * (879712621310223009142201 : Int) = (26108633389654163805625 : Int) * 1 * 879712621310223009142201 := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082F02LogP0 * (q11EdgeS005G036082F02LogY ^ 2)) = N3.frac (26108633389654163805625) (879712621310223009142201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (879712621310223009142201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (879712621310223009142201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (26108633389654163805625 : Int) * 879712621310223009142201 = (26108633389654163805625 : Int) * 879712621310223009142201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G036082F02LogP0 * (q11EdgeS005G036082F02LogY ^ 2)) = q11EdgeS005G036082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082F02LogY ^ 2) 0 q11EdgeS005G036082F02LogP0 q11EdgeS005G036082F02LogP1 q11EdgeS005G036082F02LogP0_exact hBridge19
theorem q11EdgeS005G036082F02LogP2_exact : (q11EdgeS005G036082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G036082F02LogP2 := by
  have hBridge1 : q11EdgeS005G036082F02LogP2 = N3.frac (681660737475364271276260292310839782781640625) (773894296092503834030223522238884125225839124401) := by simp only [q11EdgeS005G036082F02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082F02LogP1 = N3.frac (26108633389654163805625) (879712621310223009142201) := by simp only [q11EdgeS005G036082F02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082F02LogY = N3.frac (-161581661675) (937929966101) := by simp only [q11EdgeS005G036082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (937929966101 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (937929966101 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (879712621310223009142201 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-161581661675 : Int) * (-161581661675 : Int) * (879712621310223009142201 : Int) = (26108633389654163805625 : Int) * 937929966101 * 937929966101 := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082F02LogY * q11EdgeS005G036082F02LogY) = N3.frac (26108633389654163805625) (879712621310223009142201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082F02LogY ^ 2) = (q11EdgeS005G036082F02LogY * q11EdgeS005G036082F02LogY) := pow_two q11EdgeS005G036082F02LogY
  have hBridge10 : (q11EdgeS005G036082F02LogY ^ 2) = N3.frac (26108633389654163805625) (879712621310223009142201) := hBridge9.trans hBridge8
  have hInt11 : (879712621310223009142201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (879712621310223009142201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (773894296092503834030223522238884125225839124401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (26108633389654163805625 : Int) * (26108633389654163805625 : Int) * (773894296092503834030223522238884125225839124401 : Int) = (681660737475364271276260292310839782781640625 : Int) * 879712621310223009142201 * 879712621310223009142201 := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082F02LogP1 * (q11EdgeS005G036082F02LogY ^ 2)) = N3.frac (681660737475364271276260292310839782781640625) (773894296092503834030223522238884125225839124401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (773894296092503834030223522238884125225839124401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (773894296092503834030223522238884125225839124401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (681660737475364271276260292310839782781640625 : Int) * 773894296092503834030223522238884125225839124401 = (681660737475364271276260292310839782781640625 : Int) * 773894296092503834030223522238884125225839124401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G036082F02LogP1 * (q11EdgeS005G036082F02LogY ^ 2)) = q11EdgeS005G036082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082F02LogY ^ 2) 1 q11EdgeS005G036082F02LogP1 q11EdgeS005G036082F02LogP2 q11EdgeS005G036082F02LogP1_exact hBridge19
theorem q11EdgeS005G036082F02LogP3_exact : (q11EdgeS005G036082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G036082F02LogP3 := by
  have hBridge1 : q11EdgeS005G036082F02LogP3 = N3.frac (17797230290865576960153051457262924827898383595817914504631103515625) (680804579832566423579078952500163217632172018266932944233843091937946601) := by simp only [q11EdgeS005G036082F02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082F02LogP2 = N3.frac (681660737475364271276260292310839782781640625) (773894296092503834030223522238884125225839124401) := by simp only [q11EdgeS005G036082F02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082F02LogY = N3.frac (-161581661675) (937929966101) := by simp only [q11EdgeS005G036082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (937929966101 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (937929966101 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (879712621310223009142201 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-161581661675 : Int) * (-161581661675 : Int) * (879712621310223009142201 : Int) = (26108633389654163805625 : Int) * 937929966101 * 937929966101 := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082F02LogY * q11EdgeS005G036082F02LogY) = N3.frac (26108633389654163805625) (879712621310223009142201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082F02LogY ^ 2) = (q11EdgeS005G036082F02LogY * q11EdgeS005G036082F02LogY) := pow_two q11EdgeS005G036082F02LogY
  have hBridge10 : (q11EdgeS005G036082F02LogY ^ 2) = N3.frac (26108633389654163805625) (879712621310223009142201) := hBridge9.trans hBridge8
  have hInt11 : (773894296092503834030223522238884125225839124401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (879712621310223009142201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (680804579832566423579078952500163217632172018266932944233843091937946601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (681660737475364271276260292310839782781640625 : Int) * (26108633389654163805625 : Int) * (680804579832566423579078952500163217632172018266932944233843091937946601 : Int) = (17797230290865576960153051457262924827898383595817914504631103515625 : Int) * 773894296092503834030223522238884125225839124401 * 879712621310223009142201 := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082F02LogP2 * (q11EdgeS005G036082F02LogY ^ 2)) = N3.frac (17797230290865576960153051457262924827898383595817914504631103515625) (680804579832566423579078952500163217632172018266932944233843091937946601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (680804579832566423579078952500163217632172018266932944233843091937946601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (680804579832566423579078952500163217632172018266932944233843091937946601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (17797230290865576960153051457262924827898383595817914504631103515625 : Int) * 680804579832566423579078952500163217632172018266932944233843091937946601 = (17797230290865576960153051457262924827898383595817914504631103515625 : Int) * 680804579832566423579078952500163217632172018266932944233843091937946601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G036082F02LogP2 * (q11EdgeS005G036082F02LogY ^ 2)) = q11EdgeS005G036082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082F02LogY ^ 2) 2 q11EdgeS005G036082F02LogP2 q11EdgeS005G036082F02LogP3 q11EdgeS005G036082F02LogP2_exact hBridge19
theorem q11EdgeS005G036082F02LogP4_exact : (q11EdgeS005G036082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G036082F02LogP4 := by
  have hBridge1 : q11EdgeS005G036082F02LogP4 = N3.frac (464661361015457488229258233326894944837204383600537788183785343162862527565649566650390625) (598912381524511995036798310241694287203528772601913426426084339642503108941601378360210353608801) := by simp only [q11EdgeS005G036082F02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082F02LogP3 = N3.frac (17797230290865576960153051457262924827898383595817914504631103515625) (680804579832566423579078952500163217632172018266932944233843091937946601) := by simp only [q11EdgeS005G036082F02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082F02LogY = N3.frac (-161581661675) (937929966101) := by simp only [q11EdgeS005G036082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (937929966101 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (937929966101 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (879712621310223009142201 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-161581661675 : Int) * (-161581661675 : Int) * (879712621310223009142201 : Int) = (26108633389654163805625 : Int) * 937929966101 * 937929966101 := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082F02LogY * q11EdgeS005G036082F02LogY) = N3.frac (26108633389654163805625) (879712621310223009142201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082F02LogY ^ 2) = (q11EdgeS005G036082F02LogY * q11EdgeS005G036082F02LogY) := pow_two q11EdgeS005G036082F02LogY
  have hBridge10 : (q11EdgeS005G036082F02LogY ^ 2) = N3.frac (26108633389654163805625) (879712621310223009142201) := hBridge9.trans hBridge8
  have hInt11 : (680804579832566423579078952500163217632172018266932944233843091937946601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (879712621310223009142201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (598912381524511995036798310241694287203528772601913426426084339642503108941601378360210353608801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (17797230290865576960153051457262924827898383595817914504631103515625 : Int) * (26108633389654163805625 : Int) * (598912381524511995036798310241694287203528772601913426426084339642503108941601378360210353608801 : Int) = (464661361015457488229258233326894944837204383600537788183785343162862527565649566650390625 : Int) * 680804579832566423579078952500163217632172018266932944233843091937946601 * 879712621310223009142201 := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082F02LogP3 * (q11EdgeS005G036082F02LogY ^ 2)) = N3.frac (464661361015457488229258233326894944837204383600537788183785343162862527565649566650390625) (598912381524511995036798310241694287203528772601913426426084339642503108941601378360210353608801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (598912381524511995036798310241694287203528772601913426426084339642503108941601378360210353608801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (598912381524511995036798310241694287203528772601913426426084339642503108941601378360210353608801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (464661361015457488229258233326894944837204383600537788183785343162862527565649566650390625 : Int) * 598912381524511995036798310241694287203528772601913426426084339642503108941601378360210353608801 = (464661361015457488229258233326894944837204383600537788183785343162862527565649566650390625 : Int) * 598912381524511995036798310241694287203528772601913426426084339642503108941601378360210353608801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G036082F02LogP3 * (q11EdgeS005G036082F02LogY ^ 2)) = q11EdgeS005G036082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082F02LogY ^ 2) 3 q11EdgeS005G036082F02LogP3 q11EdgeS005G036082F02LogP4 q11EdgeS005G036082F02LogP3_exact hBridge19
theorem q11EdgeS005G036082F02LogP5_exact : (q11EdgeS005G036082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G036082F02LogP5 := by
  have hBridge1 : q11EdgeS005G036082F02LogP5 = N3.frac (12131673125090320966541249682292177116855933340869445000593447818225660629018965890522821349312729740142822265625) (526870781086076824108816890873167792612064732543610310565652654490125304050555602423695301752591735751097527595734111001) := by simp only [q11EdgeS005G036082F02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082F02LogP4 = N3.frac (464661361015457488229258233326894944837204383600537788183785343162862527565649566650390625) (598912381524511995036798310241694287203528772601913426426084339642503108941601378360210353608801) := by simp only [q11EdgeS005G036082F02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082F02LogY = N3.frac (-161581661675) (937929966101) := by simp only [q11EdgeS005G036082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (937929966101 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (937929966101 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (879712621310223009142201 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-161581661675 : Int) * (-161581661675 : Int) * (879712621310223009142201 : Int) = (26108633389654163805625 : Int) * 937929966101 * 937929966101 := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082F02LogY * q11EdgeS005G036082F02LogY) = N3.frac (26108633389654163805625) (879712621310223009142201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082F02LogY ^ 2) = (q11EdgeS005G036082F02LogY * q11EdgeS005G036082F02LogY) := pow_two q11EdgeS005G036082F02LogY
  have hBridge10 : (q11EdgeS005G036082F02LogY ^ 2) = N3.frac (26108633389654163805625) (879712621310223009142201) := hBridge9.trans hBridge8
  have hInt11 : (598912381524511995036798310241694287203528772601913426426084339642503108941601378360210353608801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (879712621310223009142201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (526870781086076824108816890873167792612064732543610310565652654490125304050555602423695301752591735751097527595734111001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (464661361015457488229258233326894944837204383600537788183785343162862527565649566650390625 : Int) * (26108633389654163805625 : Int) * (526870781086076824108816890873167792612064732543610310565652654490125304050555602423695301752591735751097527595734111001 : Int) = (12131673125090320966541249682292177116855933340869445000593447818225660629018965890522821349312729740142822265625 : Int) * 598912381524511995036798310241694287203528772601913426426084339642503108941601378360210353608801 * 879712621310223009142201 := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082F02LogP4 * (q11EdgeS005G036082F02LogY ^ 2)) = N3.frac (12131673125090320966541249682292177116855933340869445000593447818225660629018965890522821349312729740142822265625) (526870781086076824108816890873167792612064732543610310565652654490125304050555602423695301752591735751097527595734111001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (526870781086076824108816890873167792612064732543610310565652654490125304050555602423695301752591735751097527595734111001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (526870781086076824108816890873167792612064732543610310565652654490125304050555602423695301752591735751097527595734111001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (12131673125090320966541249682292177116855933340869445000593447818225660629018965890522821349312729740142822265625 : Int) * 526870781086076824108816890873167792612064732543610310565652654490125304050555602423695301752591735751097527595734111001 = (12131673125090320966541249682292177116855933340869445000593447818225660629018965890522821349312729740142822265625 : Int) * 526870781086076824108816890873167792612064732543610310565652654490125304050555602423695301752591735751097527595734111001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G036082F02LogP4 * (q11EdgeS005G036082F02LogY ^ 2)) = q11EdgeS005G036082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082F02LogY ^ 2) 4 q11EdgeS005G036082F02LogP4 q11EdgeS005G036082F02LogP5 q11EdgeS005G036082F02LogP4_exact hBridge19
theorem q11EdgeS005G036082F02LogP6_exact : (q11EdgeS005G036082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G036082F02LogP6 := by
  have hBridge1 : q11EdgeS005G036082F02LogP6 = N3.frac (316741406026103229087873244336204529712358148682111327721517693009425526043597666555665030184394843831004595798058447897434234619140625) (463494875920997308681747888600527547193340522772661447420021520556650738142246591245136501877137876029641287045621730686545634621311208327453201) := by simp only [q11EdgeS005G036082F02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082F02LogP5 = N3.frac (12131673125090320966541249682292177116855933340869445000593447818225660629018965890522821349312729740142822265625) (526870781086076824108816890873167792612064732543610310565652654490125304050555602423695301752591735751097527595734111001) := by simp only [q11EdgeS005G036082F02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082F02LogY = N3.frac (-161581661675) (937929966101) := by simp only [q11EdgeS005G036082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (937929966101 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (937929966101 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (879712621310223009142201 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-161581661675 : Int) * (-161581661675 : Int) * (879712621310223009142201 : Int) = (26108633389654163805625 : Int) * 937929966101 * 937929966101 := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082F02LogY * q11EdgeS005G036082F02LogY) = N3.frac (26108633389654163805625) (879712621310223009142201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082F02LogY ^ 2) = (q11EdgeS005G036082F02LogY * q11EdgeS005G036082F02LogY) := pow_two q11EdgeS005G036082F02LogY
  have hBridge10 : (q11EdgeS005G036082F02LogY ^ 2) = N3.frac (26108633389654163805625) (879712621310223009142201) := hBridge9.trans hBridge8
  have hInt11 : (526870781086076824108816890873167792612064732543610310565652654490125304050555602423695301752591735751097527595734111001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (879712621310223009142201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (463494875920997308681747888600527547193340522772661447420021520556650738142246591245136501877137876029641287045621730686545634621311208327453201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (12131673125090320966541249682292177116855933340869445000593447818225660629018965890522821349312729740142822265625 : Int) * (26108633389654163805625 : Int) * (463494875920997308681747888600527547193340522772661447420021520556650738142246591245136501877137876029641287045621730686545634621311208327453201 : Int) = (316741406026103229087873244336204529712358148682111327721517693009425526043597666555665030184394843831004595798058447897434234619140625 : Int) * 526870781086076824108816890873167792612064732543610310565652654490125304050555602423695301752591735751097527595734111001 * 879712621310223009142201 := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082F02LogP5 * (q11EdgeS005G036082F02LogY ^ 2)) = N3.frac (316741406026103229087873244336204529712358148682111327721517693009425526043597666555665030184394843831004595798058447897434234619140625) (463494875920997308681747888600527547193340522772661447420021520556650738142246591245136501877137876029641287045621730686545634621311208327453201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (463494875920997308681747888600527547193340522772661447420021520556650738142246591245136501877137876029641287045621730686545634621311208327453201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (463494875920997308681747888600527547193340522772661447420021520556650738142246591245136501877137876029641287045621730686545634621311208327453201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (316741406026103229087873244336204529712358148682111327721517693009425526043597666555665030184394843831004595798058447897434234619140625 : Int) * 463494875920997308681747888600527547193340522772661447420021520556650738142246591245136501877137876029641287045621730686545634621311208327453201 = (316741406026103229087873244336204529712358148682111327721517693009425526043597666555665030184394843831004595798058447897434234619140625 : Int) * 463494875920997308681747888600527547193340522772661447420021520556650738142246591245136501877137876029641287045621730686545634621311208327453201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G036082F02LogP5 * (q11EdgeS005G036082F02LogY ^ 2)) = q11EdgeS005G036082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082F02LogY ^ 2) 5 q11EdgeS005G036082F02LogP5 q11EdgeS005G036082F02LogP6 q11EdgeS005G036082F02LogP5_exact hBridge19
def q11EdgeS005G036082F02LogPositive : QI := ⟨((1903717985405 : Rat) / 1099511627776), ((1903717985941 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G036082F02LogPositive_exact : logPos q11EdgeS005G036082F02LogArgument q11EdgeS005G036082F02LogK = q11EdgeS005G036082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G036082F02LogArgument q11EdgeS005G036082F02LogK q11EdgeS005G036082F02LogDown q11EdgeS005G036082F02LogUp q11EdgeS005G036082F02LogY q11EdgeS005G036082F02LogH0 q11EdgeS005G036082F02LogP6 q11EdgeS005G036082F02LogPositive
    q11EdgeS005G036082F02LogDown_exact q11EdgeS005G036082F02LogUp_exact q11EdgeS005G036082F02LogY_exact q11EdgeS005G036082F02LogH0_exact q11EdgeS005G036082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082F02LogDown = N3.frac (388174152213) (549755813888) := by simp only [q11EdgeS005G036082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G036082F02LogUp = N3.frac (776348304427) (1099511627776) := by simp only [q11EdgeS005G036082F02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G036082F02LogY = N3.frac (-161581661675) (937929966101) := by simp only [q11EdgeS005G036082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G036082F02LogH0 = N3.frac (52685609330152915364361526877129184771696015320770668094712036852496934447261280408632850384964625672004315902849728574724) (52160207327521605586772872196443611468594408521817420745999612794522405101005004639945834873506581839358655231977676989099) := by simp only [q11EdgeS005G036082F02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G036082F02LogP6 = N3.frac (316741406026103229087873244336204529712358148682111327721517693009425526043597666555665030184394843831004595798058447897434234619140625) (463494875920997308681747888600527547193340522772661447420021520556650738142246591245136501877137876029641287045621730686545634621311208327453201) := by simp only [q11EdgeS005G036082F02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (388174152213 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G036082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (937929966101 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-161581661675 : Int) * 1 < (0 : Int) * 937929966101 := by decide +kernel
  have hBridge16 : q11EdgeS005G036082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G036082F02LogY) = N3.frac (161581661675) (937929966101) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-161581661675) (937929966101))
  have hInt18 : (937929966101 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (52160207327521605586772872196443611468594408521817420745999612794522405101005004639945834873506581839358655231977676989099 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (48922621490523471332346972233196761917496768410986358959206670959725525294870613482975744613384171927590045729309768869574352816532999 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-161581661675 : Int) * (52685609330152915364361526877129184771696015320770668094712036852496934447261280408632850384964625672004315902849728574724 : Int) * (48922621490523471332346972233196761917496768410986358959206670959725525294870613482975744613384171927590045729309768869574352816532999 : Int) = (-8513028301925991746419173588246707229048747663506382692343477195250291540832025341315018980194247652176820891354087010926633324502700 : Int) * 937929966101 * 52160207327521605586772872196443611468594408521817420745999612794522405101005004639945834873506581839358655231977676989099 := by decide +kernel
  have hBridge22 : (q11EdgeS005G036082F02LogY * q11EdgeS005G036082F02LogH0) = N3.frac (-8513028301925991746419173588246707229048747663506382692343477195250291540832025341315018980194247652176820891354087010926633324502700) (48922621490523471332346972233196761917496768410986358959206670959725525294870613482975744613384171927590045729309768869574352816532999) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (48922621490523471332346972233196761917496768410986358959206670959725525294870613482975744613384171927590045729309768869574352816532999 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (48922621490523471332346972233196761917496768410986358959206670959725525294870613482975744613384171927590045729309768869574352816532999 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-8513028301925991746419173588246707229048747663506382692343477195250291540832025341315018980194247652176820891354087010926633324502700 : Int) * (48922621490523471332346972233196761917496768410986358959206670959725525294870613482975744613384171927590045729309768869574352816532999 : Int) = (-17026056603851983492838347176493414458097495327012765384686954390500583081664050682630037960388495304353641782708174021853266649005400 : Int) * 1 * 48922621490523471332346972233196761917496768410986358959206670959725525294870613482975744613384171927590045729309768869574352816532999 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G036082F02LogY * q11EdgeS005G036082F02LogH0)) = N3.frac (-17026056603851983492838347176493414458097495327012765384686954390500583081664050682630037960388495304353641782708174021853266649005400) (48922621490523471332346972233196761917496768410986358959206670959725525294870613482975744613384171927590045729309768869574352816532999) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (937929966101 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (463494875920997308681747888600527547193340522772661447420021520556650738142246591245136501877137876029641287045621730686545634621311208327453201 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (434725733260568206885984030152521126669766554217111969908210378684389901475853973042533682586741650931384592829890000303300698537155953598739529721593939301 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (161581661675 : Int) * (316741406026103229087873244336204529712358148682111327721517693009425526043597666555665030184394843831004595798058447897434234619140625 : Int) * (434725733260568206885984030152521126669766554217111969908210378684389901475853973042533682586741650931384592829890000303300698537155953598739529721593939301 : Int) = (51179602706973618181101753411617210273584739446782259680583320489375507935285499457216929461883550520515845473612006750038833598792552947998046875 : Int) * 937929966101 * 463494875920997308681747888600527547193340522772661447420021520556650738142246591245136501877137876029641287045621730686545634621311208327453201 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G036082F02LogY) * q11EdgeS005G036082F02LogP6) = N3.frac (51179602706973618181101753411617210273584739446782259680583320489375507935285499457216929461883550520515845473612006750038833598792552947998046875) (434725733260568206885984030152521126669766554217111969908210378684389901475853973042533682586741650931384592829890000303300698537155953598739529721593939301) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (937929966101 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (937929966101 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (879712621310223009142201 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-161581661675 : Int) * (-161581661675 : Int) * (879712621310223009142201 : Int) = (26108633389654163805625 : Int) * 937929966101 * 937929966101 := by decide +kernel
  have hBridge37 : (q11EdgeS005G036082F02LogY * q11EdgeS005G036082F02LogY) = N3.frac (26108633389654163805625) (879712621310223009142201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G036082F02LogY ^ 2) = (q11EdgeS005G036082F02LogY * q11EdgeS005G036082F02LogY) := pow_two q11EdgeS005G036082F02LogY
  have hBridge39 : (q11EdgeS005G036082F02LogY ^ 2) = N3.frac (26108633389654163805625) (879712621310223009142201) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (879712621310223009142201 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (879712621310223009142201 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 879712621310223009142201 - (26108633389654163805625 : Int) * 1) * (879712621310223009142201 : Int) = (853603987920568845336576 : Int) * 1 * 879712621310223009142201 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G036082F02LogY ^ 2)) = N3.frac (853603987920568845336576) (879712621310223009142201) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (434725733260568206885984030152521126669766554217111969908210378684389901475853973042533682586741650931384592829890000303300698537155953598739529721593939301 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (879712621310223009142201 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (421823684887266252754960891578169100842242776542666962996662371623709664364792112533959148549386693994832537855641662084298730949559897418698486539328946176 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (853603987920568845336576 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (51179602706973618181101753411617210273584739446782259680583320489375507935285499457216929461883550520515845473612006750038833598792552947998046875 : Int) * 879712621310223009142201 * (421823684887266252754960891578169100842242776542666962996662371623709664364792112533959148549386693994832537855641662084298730949559897418698486539328946176 : Int) = (51179602706973618181101753411617210273584739446782259680583320489375507935285499457216929461883550520515845473612006750038833598792552947998046875 : Int) * 434725733260568206885984030152521126669766554217111969908210378684389901475853973042533682586741650931384592829890000303300698537155953598739529721593939301 * (853603987920568845336576 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G036082F02LogY) * q11EdgeS005G036082F02LogP6) / ((1 : Rat) - (q11EdgeS005G036082F02LogY ^ 2))) = N3.frac (51179602706973618181101753411617210273584739446782259680583320489375507935285499457216929461883550520515845473612006750038833598792552947998046875) (421823684887266252754960891578169100842242776542666962996662371623709664364792112533959148549386693994832537855641662084298730949559897418698486539328946176) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (421823684887266252754960891578169100842242776542666962996662371623709664364792112533959148549386693994832537855641662084298730949559897418698486539328946176 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (210911842443633126377480445789084550421121388271333481498331185811854832182396056266979574274693346997416268927820831042149365474779948709349243269664473088 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (51179602706973618181101753411617210273584739446782259680583320489375507935285499457216929461883550520515845473612006750038833598792552947998046875 : Int) * (210911842443633126377480445789084550421121388271333481498331185811854832182396056266979574274693346997416268927820831042149365474779948709349243269664473088 : Int) = (51179602706973618181101753411617210273584739446782259680583320489375507935285499457216929461883550520515845473612006750038833598792552947998046875 : Int) * 1 * 421823684887266252754960891578169100842242776542666962996662371623709664364792112533959148549386693994832537855641662084298730949559897418698486539328946176 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G036082F02LogY) * q11EdgeS005G036082F02LogP6) / ((1 : Rat) - (q11EdgeS005G036082F02LogY ^ 2)))) = N3.frac (51179602706973618181101753411617210273584739446782259680583320489375507935285499457216929461883550520515845473612006750038833598792552947998046875) (210911842443633126377480445789084550421121388271333481498331185811854832182396056266979574274693346997416268927820831042149365474779948709349243269664473088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS005G036082F02LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS005G036082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G036082F02LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G036082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((776348304427 : Int) * 549755813888 - (388174152213 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeS005G036082F02LogUp - q11EdgeS005G036082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (776348304426 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (388174152213 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (776348304426 : Int) = (1 : Int) * 1099511627776 * (388174152213 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G036082F02LogUp - q11EdgeS005G036082F02LogDown) / q11EdgeS005G036082F02LogDown) = N3.frac (1) (776348304426) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (48922621490523471332346972233196761917496768410986358959206670959725525294870613482975744613384171927590045729309768869574352816532999 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (210911842443633126377480445789084550421121388271333481498331185811854832182396056266979574274693346997416268927820831042149365474779948709349243269664473088 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (773343422293321463384094967893310018210778423661556098827214347976801051335452206312258439007208938990526319402009713821214340074193145267613891988769734656 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-17026056603851983492838347176493414458097495327012765384686954390500583081664050682630037960388495304353641782708174021853266649005400 : Int) * 210911842443633126377480445789084550421121388271333481498331185811854832182396056266979574274693346997416268927820831042149365474779948709349243269664473088 - (51179602706973618181101753411617210273584739446782259680583320489375507935285499457216929461883550520515845473612006750038833598792552947998046875 : Int) * 48922621490523471332346972233196761917496768410986358959206670959725525294870613482975744613384171927590045729309768869574352816532999) * (773343422293321463384094967893310018210778423661556098827214347976801051335452206312258439007208938990526319402009713821214340074193145267613891988769734656 : Int) = (-269139070847091690217944083678934567856199765131375988480683736092515720614383850531495203846338422671071678091186964617194202686779275837443185854115829475 : Int) * 48922621490523471332346972233196761917496768410986358959206670959725525294870613482975744613384171927590045729309768869574352816532999 * 210911842443633126377480445789084550421121388271333481498331185811854832182396056266979574274693346997416268927820831042149365474779948709349243269664473088 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G036082F02LogY * q11EdgeS005G036082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G036082F02LogY) * q11EdgeS005G036082F02LogP6) / ((1 : Rat) - (q11EdgeS005G036082F02LogY ^ 2))))) = N3.frac (-269139070847091690217944083678934567856199765131375988480683736092515720614383850531495203846338422671071678091186964617194202686779275837443185854115829475) (773343422293321463384094967893310018210778423661556098827214347976801051335452206312258439007208938990526319402009713821214340074193145267613891988769734656) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G036082F02LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (773343422293321463384094967893310018210778423661556098827214347976801051335452206312258439007208938990526319402009713821214340074193145267613891988769734656 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (368758879801426631633803829142241486649884425955560731328589605320358777682996848255280704024891347403777274800305230055434389149757931360060640329728000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-269139070847091690217944083678934567856199765131375988480683736092515720614383850531495203846338422671071678091186964617194202686779275837443185854115829475 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 773343422293321463384094967893310018210778423661556098827214347976801051335452206312258439007208938990526319402009713821214340074193145267613891988769734656) * (368758879801426631633803829142241486649884425955560731328589605320358777682996848255280704024891347403777274800305230055434389149757931360060640329728000000000000000000000 : Int) = (638477023818251176338881833794185376286528511591054607365495535426608680983726148530248291786292467582243686602838325707374824599725288214613050565189666900769171678236353 : Int) * 773343422293321463384094967893310018210778423661556098827214347976801051335452206312258439007208938990526319402009713821214340074193145267613891988769734656 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G036082F02LogY * q11EdgeS005G036082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G036082F02LogY) * q11EdgeS005G036082F02LogP6) / ((1 : Rat) - (q11EdgeS005G036082F02LogY ^ 2))))) + ((q11EdgeS005G036082F02LogK : Rat) * L2.lo)) = N3.frac (638477023818251176338881833794185376286528511591054607365495535426608680983726148530248291786292467582243686602838325707374824599725288214613050565189666900769171678236353) (368758879801426631633803829142241486649884425955560731328589605320358777682996848255280704024891347403777274800305230055434389149757931360060640329728000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (48922621490523471332346972233196761917496768410986358959206670959725525294870613482975744613384171927590045729309768869574352816532999 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (210911842443633126377480445789084550421121388271333481498331185811854832182396056266979574274693346997416268927820831042149365474779948709349243269664473088 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (2320030266879964390152284903679930054632335270984668296481643043930403154006356618936775317021626816971578958206029141463643020222579435802841675966309203968 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-17026056603851983492838347176493414458097495327012765384686954390500583081664050682630037960388495304353641782708174021853266649005400 : Int) * 210911842443633126377480445789084550421121388271333481498331185811854832182396056266979574274693346997416268927820831042149365474779948709349243269664473088 + (51179602706973618181101753411617210273584739446782259680583320489375507935285499457216929461883550520515845473612006750038833598792552947998046875 : Int) * 48922621490523471332346972233196761917496768410986358959206670959725525294870613482975744613384171927590045729309768869574352816532999) * (2320030266879964390152284903679930054632335270984668296481643043930403154006356618936775317021626816971578958206029141463643020222579435802841675966309203968 : Int) = (-807417211415323811100412651052565128513020669375263697612841495304714111076890377018204623480242819851776922822212293432118459559483488338893392706390457175 : Int) * 48922621490523471332346972233196761917496768410986358959206670959725525294870613482975744613384171927590045729309768869574352816532999 * 210911842443633126377480445789084550421121388271333481498331185811854832182396056266979574274693346997416268927820831042149365474779948709349243269664473088 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G036082F02LogY * q11EdgeS005G036082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G036082F02LogY) * q11EdgeS005G036082F02LogP6) / ((1 : Rat) - (q11EdgeS005G036082F02LogY ^ 2))))) = N3.frac (-807417211415323811100412651052565128513020669375263697612841495304714111076890377018204623480242819851776922822212293432118459559483488338893392706390457175) (2320030266879964390152284903679930054632335270984668296481643043930403154006356618936775317021626816971578958206029141463643020222579435802841675966309203968) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2320030266879964390152284903679930054632335270984668296481643043930403154006356618936775317021626816971578958206029141463643020222579435802841675966309203968 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (776348304426 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (2320030266879964390152284903679930054632335270984668296481643043930403154006356618936775317021626816971578958206029141463643020222579435802841675966309203968 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-807417211415323811100412651052565128513020669375263697612841495304714111076890377018204623480242819851776922822212293432118459559483488338893392706390457175 : Int) * 776348304426 + (1 : Int) * 2320030266879964390152284903679930054632335270984668296481643043930403154006356618936775317021626816971578958206029141463643020222579435802841675966309203968) * (2320030266879964390152284903679930054632335270984668296481643043930403154006356618936775317021626816971578958206029141463643020222579435802841675966309203968 : Int) = (-807417211412335422700961840979067190128434711288597075454464644832438068411972274770696854001688686861544273118204605944082478390443264555250730038873291607 : Int) * 2320030266879964390152284903679930054632335270984668296481643043930403154006356618936775317021626816971578958206029141463643020222579435802841675966309203968 * 776348304426 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G036082F02LogY * q11EdgeS005G036082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G036082F02LogY) * q11EdgeS005G036082F02LogP6) / ((1 : Rat) - (q11EdgeS005G036082F02LogY ^ 2))))) + ((q11EdgeS005G036082F02LogUp - q11EdgeS005G036082F02LogDown) / q11EdgeS005G036082F02LogDown)) = N3.frac (-807417211412335422700961840979067190128434711288597075454464644832438068411972274770696854001688686861544273118204605944082478390443264555250730038873291607) (2320030266879964390152284903679930054632335270984668296481643043930403154006356618936775317021626816971578958206029141463643020222579435802841675966309203968) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G036082F02LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2320030266879964390152284903679930054632335270984668296481643043930403154006356618936775317021626816971578958206029141463643020222579435802841675966309203968 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (1106276639404279894901411487426724459949653277866682193985768815961076333048990544765842112074674042211331824400915690166303167449273794080181920989184000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-807417211412335422700961840979067190128434711288597075454464644832438068411972274770696854001688686861544273118204605944082478390443264555250730038873291607 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 2320030266879964390152284903679930054632335270984668296481643043930403154006356618936775317021626816971578958206029141463643020222579435802841675966309203968) * (1106276639404279894901411487426724459949653277866682193985768815961076333048990544765842112074674042211331824400915690166303167449273794080181920989184000000000000000000000 : Int) = (1915431071993073902532647441565421465568904381865110748285662960334307119344603531590987092899306351630017100642189011411682343970013577113640938396839073222281520270332861 : Int) * 2320030266879964390152284903679930054632335270984668296481643043930403154006356618936775317021626816971578958206029141463643020222579435802841675966309203968 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G036082F02LogY * q11EdgeS005G036082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G036082F02LogY) * q11EdgeS005G036082F02LogP6) / ((1 : Rat) - (q11EdgeS005G036082F02LogY ^ 2))))) + ((q11EdgeS005G036082F02LogUp - q11EdgeS005G036082F02LogDown) / q11EdgeS005G036082F02LogDown)) + ((q11EdgeS005G036082F02LogK : Rat) * L2.hi)) = N3.frac (1915431071993073902532647441565421465568904381865110748285662960334307119344603531590987092899306351630017100642189011411682343970013577113640938396839073222281520270332861) (1106276639404279894901411487426724459949653277866682193985768815961076333048990544765842112074674042211331824400915690166303167449273794080181920989184000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (368758879801426631633803829142241486649884425955560731328589605320358777682996848255280704024891347403777274800305230055434389149757931360060640329728000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (1903717985405 : Int) * 368758879801426631633803829142241486649884425955560731328589605320358777682996848255280704024891347403777274800305230055434389149757931360060640329728000000000000000000000 ≤ (638477023818251176338881833794185376286528511591054607365495535426608680983726148530248291786292467582243686602838325707374824599725288214613050565189666900769171678236353 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (638477023818251176338881833794185376286528511591054607365495535426608680983726148530248291786292467582243686602838325707374824599725288214613050565189666900769171678236353 : Int) * 1099511627776 < ((1903717985405 : Int)+1) * 368758879801426631633803829142241486649884425955560731328589605320358777682996848255280704024891347403777274800305230055434389149757931360060640329728000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G036082F02LogY * q11EdgeS005G036082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G036082F02LogY) * q11EdgeS005G036082F02LogP6) / ((1 : Rat) - (q11EdgeS005G036082F02LogY ^ 2))))) + ((q11EdgeS005G036082F02LogK : Rat) * L2.lo))) = N3.frac (1903717985405) 1099511627776 := root129_rdn_cert (1903717985405 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1106276639404279894901411487426724459949653277866682193985768815961076333048990544765842112074674042211331824400915690166303167449273794080181920989184000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((1903717985941 : Int)-1) * 1106276639404279894901411487426724459949653277866682193985768815961076333048990544765842112074674042211331824400915690166303167449273794080181920989184000000000000000000000 < (1915431071993073902532647441565421465568904381865110748285662960334307119344603531590987092899306351630017100642189011411682343970013577113640938396839073222281520270332861 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (1915431071993073902532647441565421465568904381865110748285662960334307119344603531590987092899306351630017100642189011411682343970013577113640938396839073222281520270332861 : Int) * 1099511627776 ≤ (1903717985941 : Int) * 1106276639404279894901411487426724459949653277866682193985768815961076333048990544765842112074674042211331824400915690166303167449273794080181920989184000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G036082F02LogY * q11EdgeS005G036082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G036082F02LogY) * q11EdgeS005G036082F02LogP6) / ((1 : Rat) - (q11EdgeS005G036082F02LogY ^ 2))))) + ((q11EdgeS005G036082F02LogUp - q11EdgeS005G036082F02LogDown) / q11EdgeS005G036082F02LogDown)) + ((q11EdgeS005G036082F02LogK : Rat) * L2.hi))) = N3.frac (1903717985941) 1099511627776 := root129_rup_cert (1903717985941 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G036082F02LogPositive.lo = N3.frac (1903717985405) (1099511627776) := by simp only [q11EdgeS005G036082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G036082F02LogPositive.hi = N3.frac (1903717985941) (1099511627776) := by simp only [q11EdgeS005G036082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (1903717985405 : Int) * 1099511627776 = (1903717985405 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G036082F02LogY * q11EdgeS005G036082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G036082F02LogY) * q11EdgeS005G036082F02LogP6) / ((1 : Rat) - (q11EdgeS005G036082F02LogY ^ 2))))) + ((q11EdgeS005G036082F02LogK : Rat) * L2.lo))) = q11EdgeS005G036082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (1903717985941 : Int) * 1099511627776 = (1903717985941 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G036082F02LogY * q11EdgeS005G036082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G036082F02LogY) * q11EdgeS005G036082F02LogP6) / ((1 : Rat) - (q11EdgeS005G036082F02LogY ^ 2))))) + ((q11EdgeS005G036082F02LogUp - q11EdgeS005G036082F02LogDown) / q11EdgeS005G036082F02LogDown)) + ((q11EdgeS005G036082F02LogK : Rat) * L2.hi))) = q11EdgeS005G036082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G036082F02LogValue : QI := ⟨((1903717985405 : Rat) / 1099511627776), ((1903717985941 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G036082F02LogValue_exact : logI q11EdgeS005G036082F02LogArgument = q11EdgeS005G036082F02LogValue := by
  refine q11LogI082_exact q11EdgeS005G036082F02LogArgument q11EdgeS005G036082F02LogK q11EdgeS005G036082F02LogPositive q11EdgeS005G036082F02LogValue q11EdgeS005G036082F02LogK_exact q11EdgeS005G036082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082F02LogArgument = N3.frac (2606105806313023623207435528978649437817301976041) (461365668752683275891641698903748484426025000000) := by simp only [q11EdgeS005G036082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (461365668752683275891641698903748484426025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 461365668752683275891641698903748484426025000000 < (2606105806313023623207435528978649437817301976041 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G036082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G036082F02LogPositive.lo = N3.frac (1903717985405) (1099511627776) := by simp only [q11EdgeS005G036082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G036082F02LogPositive.hi = N3.frac (1903717985941) (1099511627776) := by simp only [q11EdgeS005G036082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G036082F02LogValue.lo = N3.frac (1903717985405) (1099511627776) := by simp only [q11EdgeS005G036082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G036082F02LogValue.hi = N3.frac (1903717985941) (1099511627776) := by simp only [q11EdgeS005G036082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1903717985405 : Int) * 1099511627776 = (1903717985405 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G036082F02LogPositive.lo = q11EdgeS005G036082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1903717985941 : Int) * 1099511627776 = (1903717985941 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G036082F02LogPositive.hi = q11EdgeS005G036082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G036082F02AtanMagnitude : Rat := ((1608858888049403689424429 : Rat) / 132961966958450000000000)
def q11EdgeS005G036082F02AtanReduced : Rat := ((132961966958450000000000 : Rat) / 1608858888049403689424429)
def q11EdgeS005G036082F02AtanRatio : Rat := ((132961966958450000000000 : Rat) / 1608858888049403689424429)
def q11EdgeS005G036082F02AtanDown : Rat := ((90867651481 : Rat) / 1099511627776)
def q11EdgeS005G036082F02AtanUp : Rat := ((45433825741 : Rat) / 549755813888)
def q11EdgeS005G036082F02AtanIndex : Nat := 0
theorem q11EdgeS005G036082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G036082F02AtanArgument = q11EdgeS005G036082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS005G036082F02AtanArgument = N3.frac (1608858888049403689424429) (132961966958450000000000) := by simp only [q11EdgeS005G036082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (132961966958450000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 132961966958450000000000 ≤ (1608858888049403689424429 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G036082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G036082F02AtanMagnitude = N3.frac (1608858888049403689424429) (132961966958450000000000) := by simp only [q11EdgeS005G036082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (132961966958450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (132961966958450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1608858888049403689424429 : Int) * 132961966958450000000000 = (1608858888049403689424429 : Int) * 132961966958450000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G036082F02AtanArgument = q11EdgeS005G036082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G036082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS005G036082F02AtanMagnitude = q11EdgeS005G036082F02AtanReduced := by
  have hBridge1 : q11EdgeS005G036082F02AtanMagnitude = N3.frac (1608858888049403689424429) (132961966958450000000000) := by simp only [q11EdgeS005G036082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (132961966958450000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 132961966958450000000000 < (1608858888049403689424429 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G036082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (132961966958450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1608858888049403689424429 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1608858888049403689424429 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 132961966958450000000000 * (1608858888049403689424429 : Int) = (132961966958450000000000 : Int) * 1 * (1608858888049403689424429 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G036082F02AtanMagnitude) = N3.frac (132961966958450000000000) (1608858888049403689424429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G036082F02AtanReduced = N3.frac (132961966958450000000000) (1608858888049403689424429) := by simp only [q11EdgeS005G036082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (1608858888049403689424429 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1608858888049403689424429 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (132961966958450000000000 : Int) * 1608858888049403689424429 = (132961966958450000000000 : Int) * 1608858888049403689424429 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G036082F02AtanMagnitude) = q11EdgeS005G036082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G036082F02AtanIndex_exact : atIdx q11EdgeS005G036082F02AtanReduced = q11EdgeS005G036082F02AtanIndex := by
  have hBridge1 : q11EdgeS005G036082F02AtanReduced = N3.frac (132961966958450000000000) (1608858888049403689424429) := by simp only [q11EdgeS005G036082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1608858888049403689424429 : Int) := by decide +kernel
  have hInt11 : 0 < (8 : Int) := by decide +kernel
  have hInt12 : (132961966958450000000000 : Int) * 8 < (1 : Int) * 1608858888049403689424429 := by decide +kernel
  have hBridge13 : q11EdgeS005G036082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS005G036082F02AtanIndex]
theorem q11EdgeS005G036082F02AtanRatio_exact : (q11EdgeS005G036082F02AtanReduced - (q11EdgeS005G036082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS005G036082F02AtanReduced * ((q11EdgeS005G036082F02AtanIndex : Rat) / 4)) = q11EdgeS005G036082F02AtanRatio := by
  have hBridge1 : q11EdgeS005G036082F02AtanReduced = N3.frac (132961966958450000000000) (1608858888049403689424429) := by simp only [q11EdgeS005G036082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS005G036082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G036082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS005G036082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G036082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1608858888049403689424429 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1608858888049403689424429 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((132961966958450000000000 : Int) * 1 - (0 : Int) * 1608858888049403689424429) * (1608858888049403689424429 : Int) = (132961966958450000000000 : Int) * 1608858888049403689424429 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeS005G036082F02AtanReduced - ((q11EdgeS005G036082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (132961966958450000000000) (1608858888049403689424429) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1608858888049403689424429 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (132961966958450000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1608858888049403689424429 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeS005G036082F02AtanReduced * ((q11EdgeS005G036082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G036082F02AtanReduced * ((q11EdgeS005G036082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1608858888049403689424429 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1608858888049403689424429 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (132961966958450000000000 : Int) * 1 * (1608858888049403689424429 : Int) = (132961966958450000000000 : Int) * 1608858888049403689424429 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G036082F02AtanReduced - ((q11EdgeS005G036082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G036082F02AtanReduced * ((q11EdgeS005G036082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (132961966958450000000000) (1608858888049403689424429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G036082F02AtanRatio = N3.frac (132961966958450000000000) (1608858888049403689424429) := by simp only [q11EdgeS005G036082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1608858888049403689424429 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1608858888049403689424429 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (132961966958450000000000 : Int) * 1608858888049403689424429 = (132961966958450000000000 : Int) * 1608858888049403689424429 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G036082F02AtanReduced - ((q11EdgeS005G036082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G036082F02AtanReduced * ((q11EdgeS005G036082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G036082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G036082F02AtanDown_exact : rdn q11EdgeS005G036082F02AtanRatio = q11EdgeS005G036082F02AtanDown := by
  have hBridge1 : q11EdgeS005G036082F02AtanRatio = N3.frac (132961966958450000000000) (1608858888049403689424429) := by simp only [q11EdgeS005G036082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1608858888049403689424429 : Nat) := by decide +kernel
  have hInt3 : (90867651481 : Int) * 1608858888049403689424429 ≤ (132961966958450000000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (132961966958450000000000 : Int) * 1099511627776 < ((90867651481 : Int)+1) * 1608858888049403689424429 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G036082F02AtanRatio) = N3.frac (90867651481) 1099511627776 := root129_rdn_cert (90867651481 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G036082F02AtanDown = N3.frac (90867651481) (1099511627776) := by simp only [q11EdgeS005G036082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (90867651481 : Int) * 1099511627776 = (90867651481 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G036082F02AtanRatio) = q11EdgeS005G036082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G036082F02AtanUp_exact : rup q11EdgeS005G036082F02AtanRatio = q11EdgeS005G036082F02AtanUp := by
  have hBridge1 : q11EdgeS005G036082F02AtanRatio = N3.frac (132961966958450000000000) (1608858888049403689424429) := by simp only [q11EdgeS005G036082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1608858888049403689424429 : Nat) := by decide +kernel
  have hInt3 : ((90867651482 : Int)-1) * 1608858888049403689424429 < (132961966958450000000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (132961966958450000000000 : Int) * 1099511627776 ≤ (90867651482 : Int) * 1608858888049403689424429 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G036082F02AtanRatio) = N3.frac (90867651482) 1099511627776 := root129_rup_cert (90867651482 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G036082F02AtanUp = N3.frac (45433825741) (549755813888) := by simp only [q11EdgeS005G036082F02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (90867651482 : Int) * 549755813888 = (45433825741 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G036082F02AtanRatio) = q11EdgeS005G036082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G036082F02AtanH0 : Rat := ((8927208516527690330198889132885238241507212193210708685610661458057729814818797192809496166102533079766734948960486764767413 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G036082F02AtanH1 : Rat := ((2457004096310649961739347578399519544031894393023107717296263169037798701958870387319692861257782907 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G036082F02AtanH2 : Rat := ((1218483149743392317791175868543501576373467637852058290839837080569574231893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G036082F02AtanH3 : Rat := ((143924342010317272241231824135276718945725640852575 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G036082F02AtanH4 : Rat := ((13223871644989868588327687 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G036082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G036082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G036082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G036082F02AtanP1 : Rat := ((8256930085672481493361 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G036082F02AtanP2 : Rat := ((68176894439683372573728568690283040687076321 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G036082F02AtanP3 : Rat := ((562931850846738556663796831171169023763110152647034292839061804881 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G036082F02AtanP4 : Rat := ((4648088935439729564364667742546499107959991472268600649923567768272519615865550878895041 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G036082F02AtanP5 : Rat := ((38378945371913679532845819049115156728632770960821441334716473239956011718309900353542087313842748229257322801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G036082F02AtanP6 : Rat := ((316892268697734705055128139731737567466452249065851448513179680532128804211458374436792454512106109556013290258864670914161315424161 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G036082F02AtanH6_exact : hsum (-q11EdgeS005G036082F02AtanDown ^ 2) 6 0 = q11EdgeS005G036082F02AtanH6 := by
  have hBridge1 : q11EdgeS005G036082F02AtanDown = N3.frac (90867651481) (1099511627776) := by simp only [q11EdgeS005G036082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (90867651481 : Int) * (90867651481 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8256930085672481493361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G036082F02AtanDown * q11EdgeS005G036082F02AtanDown) = N3.frac (8256930085672481493361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082F02AtanDown ^ 2) = (q11EdgeS005G036082F02AtanDown * q11EdgeS005G036082F02AtanDown) := pow_two q11EdgeS005G036082F02AtanDown
  have hBridge8 : (q11EdgeS005G036082F02AtanDown ^ 2) = N3.frac (8256930085672481493361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082F02AtanDown ^ 2)) = N3.frac (-8256930085672481493361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8256930085672481493361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082F02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G036082F02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G036082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G036082F02AtanH5_exact : hsum (-q11EdgeS005G036082F02AtanDown ^ 2) 5 1 = q11EdgeS005G036082F02AtanH5 := by
  have hBridge1 : q11EdgeS005G036082F02AtanDown = N3.frac (90867651481) (1099511627776) := by simp only [q11EdgeS005G036082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (90867651481 : Int) * (90867651481 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8256930085672481493361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G036082F02AtanDown * q11EdgeS005G036082F02AtanDown) = N3.frac (8256930085672481493361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082F02AtanDown ^ 2) = (q11EdgeS005G036082F02AtanDown * q11EdgeS005G036082F02AtanDown) := pow_two q11EdgeS005G036082F02AtanDown
  have hBridge8 : (q11EdgeS005G036082F02AtanDown ^ 2) = N3.frac (8256930085672481493361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082F02AtanDown ^ 2)) = N3.frac (-8256930085672481493361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8256930085672481493361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082F02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G036082F02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G036082F02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G036082F02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-8256930085672481493361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G036082F02AtanDown ^ 2)) * q11EdgeS005G036082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G036082F02AtanDown ^ 2)) * q11EdgeS005G036082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G036082F02AtanDown ^ 2)) * q11EdgeS005G036082F02AtanH6)) = q11EdgeS005G036082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G036082F02AtanDown ^ 2) 5 0 q11EdgeS005G036082F02AtanH6 q11EdgeS005G036082F02AtanH5 q11EdgeS005G036082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2a5d9302a2bc8dbd : q11EdgeS005G036082F02AtanH4 = N3.frac (13223871644989868588327687) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G036082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082F02AtanH4_exact : hsum (-q11EdgeS005G036082F02AtanDown ^ 2) 4 2 = q11EdgeS005G036082F02AtanH4 := by
  have hBridge1 : q11EdgeS005G036082F02AtanDown = N3.frac (90867651481) (1099511627776) := by simp only [q11EdgeS005G036082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (90867651481 : Int) * (90867651481 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8256930085672481493361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G036082F02AtanDown * q11EdgeS005G036082F02AtanDown) = N3.frac (8256930085672481493361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082F02AtanDown ^ 2) = (q11EdgeS005G036082F02AtanDown * q11EdgeS005G036082F02AtanDown) := pow_two q11EdgeS005G036082F02AtanDown
  have hBridge8 : (q11EdgeS005G036082F02AtanDown ^ 2) = N3.frac (8256930085672481493361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082F02AtanDown ^ 2)) = N3.frac (-8256930085672481493361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8256930085672481493361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082F02AtanH4 = N3.frac (13223871644989868588327687) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2a5d9302a2bc8dbd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G036082F02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G036082F02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-8256930085672481493361 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-8256930085672481493361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G036082F02AtanDown ^ 2)) * q11EdgeS005G036082F02AtanH5) = N3.frac (-8256930085672481493361) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-8256930085672481493361 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13223871644989868588327687 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G036082F02AtanDown ^ 2)) * q11EdgeS005G036082F02AtanH5)) = N3.frac (13223871644989868588327687) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13223871644989868588327687 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13223871644989868588327687 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G036082F02AtanDown ^ 2)) * q11EdgeS005G036082F02AtanH5)) = q11EdgeS005G036082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G036082F02AtanDown ^ 2) 4 1 q11EdgeS005G036082F02AtanH5 q11EdgeS005G036082F02AtanH4 q11EdgeS005G036082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7f457b4154e298b4 : q11EdgeS005G036082F02AtanH3 = N3.frac (143924342010317272241231824135276718945725640852575) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G036082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082F02AtanH3_exact : hsum (-q11EdgeS005G036082F02AtanDown ^ 2) 3 3 = q11EdgeS005G036082F02AtanH3 := by
  have hBridge1 : q11EdgeS005G036082F02AtanDown = N3.frac (90867651481) (1099511627776) := by simp only [q11EdgeS005G036082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (90867651481 : Int) * (90867651481 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8256930085672481493361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G036082F02AtanDown * q11EdgeS005G036082F02AtanDown) = N3.frac (8256930085672481493361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082F02AtanDown ^ 2) = (q11EdgeS005G036082F02AtanDown * q11EdgeS005G036082F02AtanDown) := pow_two q11EdgeS005G036082F02AtanDown
  have hBridge8 : (q11EdgeS005G036082F02AtanDown ^ 2) = N3.frac (8256930085672481493361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082F02AtanDown ^ 2)) = N3.frac (-8256930085672481493361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8256930085672481493361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082F02AtanH3 = N3.frac (143924342010317272241231824135276718945725640852575) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7f457b4154e298b4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G036082F02AtanH4 = N3.frac (13223871644989868588327687) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2a5d9302a2bc8dbd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-8256930085672481493361 : Int) * (13223871644989868588327687 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-109188583634588094418996329090757142887382986007 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G036082F02AtanDown ^ 2)) * q11EdgeS005G036082F02AtanH4) = N3.frac (-109188583634588094418996329090757142887382986007) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-109188583634588094418996329090757142887382986007 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143924342010317272241231824135276718945725640852575 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G036082F02AtanDown ^ 2)) * q11EdgeS005G036082F02AtanH4)) = N3.frac (143924342010317272241231824135276718945725640852575) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143924342010317272241231824135276718945725640852575 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143924342010317272241231824135276718945725640852575 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G036082F02AtanDown ^ 2)) * q11EdgeS005G036082F02AtanH4)) = q11EdgeS005G036082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G036082F02AtanDown ^ 2) 3 2 q11EdgeS005G036082F02AtanH4 q11EdgeS005G036082F02AtanH3 q11EdgeS005G036082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5595c0bded8fd13b : q11EdgeS005G036082F02AtanH2 = N3.frac (1218483149743392317791175868543501576373467637852058290839837080569574231893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G036082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082F02AtanH2_exact : hsum (-q11EdgeS005G036082F02AtanDown ^ 2) 2 4 = q11EdgeS005G036082F02AtanH2 := by
  have hBridge1 : q11EdgeS005G036082F02AtanDown = N3.frac (90867651481) (1099511627776) := by simp only [q11EdgeS005G036082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (90867651481 : Int) * (90867651481 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8256930085672481493361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G036082F02AtanDown * q11EdgeS005G036082F02AtanDown) = N3.frac (8256930085672481493361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082F02AtanDown ^ 2) = (q11EdgeS005G036082F02AtanDown * q11EdgeS005G036082F02AtanDown) := pow_two q11EdgeS005G036082F02AtanDown
  have hBridge8 : (q11EdgeS005G036082F02AtanDown ^ 2) = N3.frac (8256930085672481493361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082F02AtanDown ^ 2)) = N3.frac (-8256930085672481493361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8256930085672481493361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082F02AtanH2 = N3.frac (1218483149743392317791175868543501576373467637852058290839837080569574231893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5595c0bded8fd13b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G036082F02AtanH3 = N3.frac (143924342010317272241231824135276718945725640852575) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7f457b4154e298b4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-8256930085672481493361 : Int) * (143924342010317272241231824135276718945725640852575 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1188373229605604522009859894268191018995740536549129427687203385242254575 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G036082F02AtanDown ^ 2)) * q11EdgeS005G036082F02AtanH3) = N3.frac (-1188373229605604522009859894268191018995740536549129427687203385242254575) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1188373229605604522009859894268191018995740536549129427687203385242254575 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1218483149743392317791175868543501576373467637852058290839837080569574231893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G036082F02AtanDown ^ 2)) * q11EdgeS005G036082F02AtanH3)) = N3.frac (1218483149743392317791175868543501576373467637852058290839837080569574231893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1218483149743392317791175868543501576373467637852058290839837080569574231893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1218483149743392317791175868543501576373467637852058290839837080569574231893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G036082F02AtanDown ^ 2)) * q11EdgeS005G036082F02AtanH3)) = q11EdgeS005G036082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G036082F02AtanDown ^ 2) 2 3 q11EdgeS005G036082F02AtanH3 q11EdgeS005G036082F02AtanH2 q11EdgeS005G036082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_bc00e234b17916b9 : q11EdgeS005G036082F02AtanH1 = N3.frac (2457004096310649961739347578399519544031894393023107717296263169037798701958870387319692861257782907) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G036082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082F02AtanH1_exact : hsum (-q11EdgeS005G036082F02AtanDown ^ 2) 1 5 = q11EdgeS005G036082F02AtanH1 := by
  have hBridge1 : q11EdgeS005G036082F02AtanDown = N3.frac (90867651481) (1099511627776) := by simp only [q11EdgeS005G036082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (90867651481 : Int) * (90867651481 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8256930085672481493361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G036082F02AtanDown * q11EdgeS005G036082F02AtanDown) = N3.frac (8256930085672481493361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082F02AtanDown ^ 2) = (q11EdgeS005G036082F02AtanDown * q11EdgeS005G036082F02AtanDown) := pow_two q11EdgeS005G036082F02AtanDown
  have hBridge8 : (q11EdgeS005G036082F02AtanDown ^ 2) = N3.frac (8256930085672481493361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082F02AtanDown ^ 2)) = N3.frac (-8256930085672481493361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8256930085672481493361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082F02AtanH1 = N3.frac (2457004096310649961739347578399519544031894393023107717296263169037798701958870387319692861257782907) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bc00e234b17916b9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G036082F02AtanH2 = N3.frac (1218483149743392317791175868543501576373467637852058290839837080569574231893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5595c0bded8fd13b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-8256930085672481493361 : Int) * (1218483149743392317791175868543501576373467637852058290839837080569574231893 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-10060930178001183426902492226313148334229330298826231992569887996865081317769447956828349153962373 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G036082F02AtanDown ^ 2)) * q11EdgeS005G036082F02AtanH2) = N3.frac (-10060930178001183426902492226313148334229330298826231992569887996865081317769447956828349153962373) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-10060930178001183426902492226313148334229330298826231992569887996865081317769447956828349153962373 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2457004096310649961739347578399519544031894393023107717296263169037798701958870387319692861257782907 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G036082F02AtanDown ^ 2)) * q11EdgeS005G036082F02AtanH2)) = N3.frac (2457004096310649961739347578399519544031894393023107717296263169037798701958870387319692861257782907) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2457004096310649961739347578399519544031894393023107717296263169037798701958870387319692861257782907 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2457004096310649961739347578399519544031894393023107717296263169037798701958870387319692861257782907 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G036082F02AtanDown ^ 2)) * q11EdgeS005G036082F02AtanH2)) = q11EdgeS005G036082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G036082F02AtanDown ^ 2) 1 4 q11EdgeS005G036082F02AtanH2 q11EdgeS005G036082F02AtanH1 q11EdgeS005G036082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_08e64f4887e864f3 : q11EdgeS005G036082F02AtanH0 = N3.frac (8927208516527690330198889132885238241507212193210708685610661458057729814818797192809496166102533079766734948960486764767413) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G036082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082F02AtanH0_exact : hsum (-q11EdgeS005G036082F02AtanDown ^ 2) 0 6 = q11EdgeS005G036082F02AtanH0 := by
  have hBridge1 : q11EdgeS005G036082F02AtanDown = N3.frac (90867651481) (1099511627776) := by simp only [q11EdgeS005G036082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (90867651481 : Int) * (90867651481 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8256930085672481493361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G036082F02AtanDown * q11EdgeS005G036082F02AtanDown) = N3.frac (8256930085672481493361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082F02AtanDown ^ 2) = (q11EdgeS005G036082F02AtanDown * q11EdgeS005G036082F02AtanDown) := pow_two q11EdgeS005G036082F02AtanDown
  have hBridge8 : (q11EdgeS005G036082F02AtanDown ^ 2) = N3.frac (8256930085672481493361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082F02AtanDown ^ 2)) = N3.frac (-8256930085672481493361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8256930085672481493361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082F02AtanH0 = N3.frac (8927208516527690330198889132885238241507212193210708685610661458057729814818797192809496166102533079766734948960486764767413) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_08e64f4887e864f3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G036082F02AtanH1 = N3.frac (2457004096310649961739347578399519544031894393023107717296263169037798701958870387319692861257782907) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bc00e234b17916b9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-8256930085672481493361 : Int) * (2457004096310649961739347578399519544031894393023107717296263169037798701958870387319692861257782907 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-20287311043447932958870798105197903045218378942550786347573212355614195469557546582224983013144506158669541925083299780427 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G036082F02AtanDown ^ 2)) * q11EdgeS005G036082F02AtanH1) = N3.frac (-20287311043447932958870798105197903045218378942550786347573212355614195469557546582224983013144506158669541925083299780427) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-20287311043447932958870798105197903045218378942550786347573212355614195469557546582224983013144506158669541925083299780427 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8927208516527690330198889132885238241507212193210708685610661458057729814818797192809496166102533079766734948960486764767413 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G036082F02AtanDown ^ 2)) * q11EdgeS005G036082F02AtanH1)) = N3.frac (8927208516527690330198889132885238241507212193210708685610661458057729814818797192809496166102533079766734948960486764767413) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8927208516527690330198889132885238241507212193210708685610661458057729814818797192809496166102533079766734948960486764767413 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8927208516527690330198889132885238241507212193210708685610661458057729814818797192809496166102533079766734948960486764767413 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G036082F02AtanDown ^ 2)) * q11EdgeS005G036082F02AtanH1)) = q11EdgeS005G036082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G036082F02AtanDown ^ 2) 0 5 q11EdgeS005G036082F02AtanH1 q11EdgeS005G036082F02AtanH0 q11EdgeS005G036082F02AtanH1_exact hBridge33
theorem q11EdgeS005G036082F02AtanP0_exact : (q11EdgeS005G036082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G036082F02AtanP0 := by
  have hBridge1 : q11EdgeS005G036082F02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G036082F02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G036082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3024807bfad4b227 : q11EdgeS005G036082F02AtanP1 = N3.frac (8256930085672481493361) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G036082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082F02AtanP1_exact : (q11EdgeS005G036082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G036082F02AtanP1 := by
  have hBridge1 : q11EdgeS005G036082F02AtanP1 = N3.frac (8256930085672481493361) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3024807bfad4b227
  have hBridge2 : q11EdgeS005G036082F02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G036082F02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082F02AtanDown = N3.frac (90867651481) (1099511627776) := by simp only [q11EdgeS005G036082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (90867651481 : Int) * (90867651481 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8256930085672481493361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G036082F02AtanDown * q11EdgeS005G036082F02AtanDown) = N3.frac (8256930085672481493361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082F02AtanDown ^ 2) = (q11EdgeS005G036082F02AtanDown * q11EdgeS005G036082F02AtanDown) := pow_two q11EdgeS005G036082F02AtanDown
  have hBridge10 : (q11EdgeS005G036082F02AtanDown ^ 2) = N3.frac (8256930085672481493361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (8256930085672481493361 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8256930085672481493361 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G036082F02AtanP0 * (q11EdgeS005G036082F02AtanDown ^ 2)) = N3.frac (8256930085672481493361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8256930085672481493361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (8256930085672481493361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082F02AtanP0 * (q11EdgeS005G036082F02AtanDown ^ 2)) = q11EdgeS005G036082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082F02AtanDown ^ 2) 0 q11EdgeS005G036082F02AtanP0 q11EdgeS005G036082F02AtanP1 q11EdgeS005G036082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9d302eccca6a15ac : q11EdgeS005G036082F02AtanP2 = N3.frac (68176894439683372573728568690283040687076321) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G036082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082F02AtanP2_exact : (q11EdgeS005G036082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G036082F02AtanP2 := by
  have hBridge1 : q11EdgeS005G036082F02AtanP2 = N3.frac (68176894439683372573728568690283040687076321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9d302eccca6a15ac
  have hBridge2 : q11EdgeS005G036082F02AtanP1 = N3.frac (8256930085672481493361) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3024807bfad4b227
  have hBridge3 : q11EdgeS005G036082F02AtanDown = N3.frac (90867651481) (1099511627776) := by simp only [q11EdgeS005G036082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (90867651481 : Int) * (90867651481 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8256930085672481493361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G036082F02AtanDown * q11EdgeS005G036082F02AtanDown) = N3.frac (8256930085672481493361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082F02AtanDown ^ 2) = (q11EdgeS005G036082F02AtanDown * q11EdgeS005G036082F02AtanDown) := pow_two q11EdgeS005G036082F02AtanDown
  have hBridge10 : (q11EdgeS005G036082F02AtanDown ^ 2) = N3.frac (8256930085672481493361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8256930085672481493361 : Int) * (8256930085672481493361 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (68176894439683372573728568690283040687076321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G036082F02AtanP1 * (q11EdgeS005G036082F02AtanDown ^ 2)) = N3.frac (68176894439683372573728568690283040687076321) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (68176894439683372573728568690283040687076321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (68176894439683372573728568690283040687076321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082F02AtanP1 * (q11EdgeS005G036082F02AtanDown ^ 2)) = q11EdgeS005G036082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082F02AtanDown ^ 2) 1 q11EdgeS005G036082F02AtanP1 q11EdgeS005G036082F02AtanP2 q11EdgeS005G036082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_778d6dcac5500200 : q11EdgeS005G036082F02AtanP3 = N3.frac (562931850846738556663796831171169023763110152647034292839061804881) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G036082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082F02AtanP3_exact : (q11EdgeS005G036082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G036082F02AtanP3 := by
  have hBridge1 : q11EdgeS005G036082F02AtanP3 = N3.frac (562931850846738556663796831171169023763110152647034292839061804881) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_778d6dcac5500200
  have hBridge2 : q11EdgeS005G036082F02AtanP2 = N3.frac (68176894439683372573728568690283040687076321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9d302eccca6a15ac
  have hBridge3 : q11EdgeS005G036082F02AtanDown = N3.frac (90867651481) (1099511627776) := by simp only [q11EdgeS005G036082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (90867651481 : Int) * (90867651481 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8256930085672481493361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G036082F02AtanDown * q11EdgeS005G036082F02AtanDown) = N3.frac (8256930085672481493361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082F02AtanDown ^ 2) = (q11EdgeS005G036082F02AtanDown * q11EdgeS005G036082F02AtanDown) := pow_two q11EdgeS005G036082F02AtanDown
  have hBridge10 : (q11EdgeS005G036082F02AtanDown ^ 2) = N3.frac (8256930085672481493361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (68176894439683372573728568690283040687076321 : Int) * (8256930085672481493361 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (562931850846738556663796831171169023763110152647034292839061804881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G036082F02AtanP2 * (q11EdgeS005G036082F02AtanDown ^ 2)) = N3.frac (562931850846738556663796831171169023763110152647034292839061804881) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (562931850846738556663796831171169023763110152647034292839061804881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (562931850846738556663796831171169023763110152647034292839061804881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082F02AtanP2 * (q11EdgeS005G036082F02AtanDown ^ 2)) = q11EdgeS005G036082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082F02AtanDown ^ 2) 2 q11EdgeS005G036082F02AtanP2 q11EdgeS005G036082F02AtanP3 q11EdgeS005G036082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a3c8a2bef966bb37 : q11EdgeS005G036082F02AtanP4 = N3.frac (4648088935439729564364667742546499107959991472268600649923567768272519615865550878895041) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G036082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082F02AtanP4_exact : (q11EdgeS005G036082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G036082F02AtanP4 := by
  have hBridge1 : q11EdgeS005G036082F02AtanP4 = N3.frac (4648088935439729564364667742546499107959991472268600649923567768272519615865550878895041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a3c8a2bef966bb37
  have hBridge2 : q11EdgeS005G036082F02AtanP3 = N3.frac (562931850846738556663796831171169023763110152647034292839061804881) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_778d6dcac5500200
  have hBridge3 : q11EdgeS005G036082F02AtanDown = N3.frac (90867651481) (1099511627776) := by simp only [q11EdgeS005G036082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (90867651481 : Int) * (90867651481 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8256930085672481493361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G036082F02AtanDown * q11EdgeS005G036082F02AtanDown) = N3.frac (8256930085672481493361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082F02AtanDown ^ 2) = (q11EdgeS005G036082F02AtanDown * q11EdgeS005G036082F02AtanDown) := pow_two q11EdgeS005G036082F02AtanDown
  have hBridge10 : (q11EdgeS005G036082F02AtanDown ^ 2) = N3.frac (8256930085672481493361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (562931850846738556663796831171169023763110152647034292839061804881 : Int) * (8256930085672481493361 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (4648088935439729564364667742546499107959991472268600649923567768272519615865550878895041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G036082F02AtanP3 * (q11EdgeS005G036082F02AtanDown ^ 2)) = N3.frac (4648088935439729564364667742546499107959991472268600649923567768272519615865550878895041) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4648088935439729564364667742546499107959991472268600649923567768272519615865550878895041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (4648088935439729564364667742546499107959991472268600649923567768272519615865550878895041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082F02AtanP3 * (q11EdgeS005G036082F02AtanDown ^ 2)) = q11EdgeS005G036082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082F02AtanDown ^ 2) 3 q11EdgeS005G036082F02AtanP3 q11EdgeS005G036082F02AtanP4 q11EdgeS005G036082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_bf7c10a93d6cb44f : q11EdgeS005G036082F02AtanP5 = N3.frac (38378945371913679532845819049115156728632770960821441334716473239956011718309900353542087313842748229257322801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G036082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082F02AtanP5_exact : (q11EdgeS005G036082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G036082F02AtanP5 := by
  have hBridge1 : q11EdgeS005G036082F02AtanP5 = N3.frac (38378945371913679532845819049115156728632770960821441334716473239956011718309900353542087313842748229257322801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bf7c10a93d6cb44f
  have hBridge2 : q11EdgeS005G036082F02AtanP4 = N3.frac (4648088935439729564364667742546499107959991472268600649923567768272519615865550878895041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a3c8a2bef966bb37
  have hBridge3 : q11EdgeS005G036082F02AtanDown = N3.frac (90867651481) (1099511627776) := by simp only [q11EdgeS005G036082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (90867651481 : Int) * (90867651481 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8256930085672481493361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G036082F02AtanDown * q11EdgeS005G036082F02AtanDown) = N3.frac (8256930085672481493361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082F02AtanDown ^ 2) = (q11EdgeS005G036082F02AtanDown * q11EdgeS005G036082F02AtanDown) := pow_two q11EdgeS005G036082F02AtanDown
  have hBridge10 : (q11EdgeS005G036082F02AtanDown ^ 2) = N3.frac (8256930085672481493361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4648088935439729564364667742546499107959991472268600649923567768272519615865550878895041 : Int) * (8256930085672481493361 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (38378945371913679532845819049115156728632770960821441334716473239956011718309900353542087313842748229257322801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G036082F02AtanP4 * (q11EdgeS005G036082F02AtanDown ^ 2)) = N3.frac (38378945371913679532845819049115156728632770960821441334716473239956011718309900353542087313842748229257322801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (38378945371913679532845819049115156728632770960821441334716473239956011718309900353542087313842748229257322801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (38378945371913679532845819049115156728632770960821441334716473239956011718309900353542087313842748229257322801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082F02AtanP4 * (q11EdgeS005G036082F02AtanDown ^ 2)) = q11EdgeS005G036082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082F02AtanDown ^ 2) 4 q11EdgeS005G036082F02AtanP4 q11EdgeS005G036082F02AtanP5 q11EdgeS005G036082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_403c6d81c6177393 : q11EdgeS005G036082F02AtanP6 = N3.frac (316892268697734705055128139731737567466452249065851448513179680532128804211458374436792454512106109556013290258864670914161315424161) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G036082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082F02AtanP6_exact : (q11EdgeS005G036082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G036082F02AtanP6 := by
  have hBridge1 : q11EdgeS005G036082F02AtanP6 = N3.frac (316892268697734705055128139731737567466452249065851448513179680532128804211458374436792454512106109556013290258864670914161315424161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_403c6d81c6177393
  have hBridge2 : q11EdgeS005G036082F02AtanP5 = N3.frac (38378945371913679532845819049115156728632770960821441334716473239956011718309900353542087313842748229257322801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bf7c10a93d6cb44f
  have hBridge3 : q11EdgeS005G036082F02AtanDown = N3.frac (90867651481) (1099511627776) := by simp only [q11EdgeS005G036082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (90867651481 : Int) * (90867651481 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8256930085672481493361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G036082F02AtanDown * q11EdgeS005G036082F02AtanDown) = N3.frac (8256930085672481493361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082F02AtanDown ^ 2) = (q11EdgeS005G036082F02AtanDown * q11EdgeS005G036082F02AtanDown) := pow_two q11EdgeS005G036082F02AtanDown
  have hBridge10 : (q11EdgeS005G036082F02AtanDown ^ 2) = N3.frac (8256930085672481493361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (38378945371913679532845819049115156728632770960821441334716473239956011718309900353542087313842748229257322801 : Int) * (8256930085672481493361 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (316892268697734705055128139731737567466452249065851448513179680532128804211458374436792454512106109556013290258864670914161315424161 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G036082F02AtanP5 * (q11EdgeS005G036082F02AtanDown ^ 2)) = N3.frac (316892268697734705055128139731737567466452249065851448513179680532128804211458374436792454512106109556013290258864670914161315424161) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (316892268697734705055128139731737567466452249065851448513179680532128804211458374436792454512106109556013290258864670914161315424161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (316892268697734705055128139731737567466452249065851448513179680532128804211458374436792454512106109556013290258864670914161315424161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082F02AtanP5 * (q11EdgeS005G036082F02AtanDown ^ 2)) = q11EdgeS005G036082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082F02AtanDown ^ 2) 5 q11EdgeS005G036082F02AtanP5 q11EdgeS005G036082F02AtanP6 q11EdgeS005G036082F02AtanP5_exact hBridge19
def q11EdgeS005G036082F02AtanSeries : QI := ⟨((12748761247881123196487208228113144386044007058735608005494209408728094379999315829390343713301597875706608117874424113938961938424777756105568503860767102863999 : Rat) / (45045 * 2 ^ 520)), ((12748761248021941911061859408874716546909002305006991226238947609891432266609681569463052386086160838626094660380057414523123532740911696522818254610432332658049 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G036082F02AtanShifted : QI := ⟨((12748761247881123196487208228113144386044007058735608005494209408728094379999315829390343713301597875706608117874424113938961938424777756105568503860767102863999 : Rat) / (45045 * 2 ^ 520)), ((12748761248021941911061859408874716546909002305006991226238947609891432266609681569463052386086160838626094660380057414523123532740911696522818254610432332658049 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G036082F02AtanPositive : QI := ⟨((4389111272327423064753942415436766891037432997093350353191346069332871051484186089160807867356632422563530764285949528669736510573542189029944881314316732483748234404192874307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4389111272330108968595871149400981796726546510086360618816813226389693367978666217570579608356329755042800522320457687385109404387299266791460596925264976966654451841191874749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS005G036082F02AtanValue : QI := ⟨((818223602781 : Rat) / 549755813888), ((409111801391 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_a93abcd3531c2732 : q11EdgeS005G036082F02AtanSeries.lo = N3.frac (12748761247881123196487208228113144386044007058735608005494209408728094379999315829390343713301597875706608117874424113938961938424777756105568503860767102863999) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G036082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ff198089f600d71b : q11EdgeS005G036082F02AtanSeries.hi = N3.frac (12748761248021941911061859408874716546909002305006991226238947609891432266609681569463052386086160838626094660380057414523123532740911696522818254610432332658049) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G036082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082F02AtanSeries_exact : atser q11EdgeS005G036082F02AtanRatio = q11EdgeS005G036082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G036082F02AtanRatio q11EdgeS005G036082F02AtanDown q11EdgeS005G036082F02AtanUp q11EdgeS005G036082F02AtanH0 q11EdgeS005G036082F02AtanP6 q11EdgeS005G036082F02AtanSeries
    q11EdgeS005G036082F02AtanDown_exact q11EdgeS005G036082F02AtanUp_exact q11EdgeS005G036082F02AtanH0_exact q11EdgeS005G036082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082F02AtanDown = N3.frac (90867651481) (1099511627776) := by simp only [q11EdgeS005G036082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G036082F02AtanUp = N3.frac (45433825741) (549755813888) := by simp only [q11EdgeS005G036082F02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G036082F02AtanH0 = N3.frac (8927208516527690330198889132885238241507212193210708685610661458057729814818797192809496166102533079766734948960486764767413) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_08e64f4887e864f3
  have hBridge7 : q11EdgeS005G036082F02AtanP6 = N3.frac (316892268697734705055128139731737567466452249065851448513179680532128804211458374436792454512106109556013290258864670914161315424161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_403c6d81c6177393
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (90867651481 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G036082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (90867651481 : Int) * (8927208516527690330198889132885238241507212193210708685610661458057729814818797192809496166102533079766734948960486764767413 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (811194472178053193210406467140374124498930665720584311241089185028669091991017132483834456848610662003517244119443834580998514509988653 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G036082F02AtanDown * q11EdgeS005G036082F02AtanH0) = N3.frac (811194472178053193210406467140374124498930665720584311241089185028669091991017132483834456848610662003517244119443834580998514509988653) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (90867651481 : Int) * (316892268697734705055128139731737567466452249065851448513179680532128804211458374436792454512106109556013290258864670914161315424161 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (28795256229049162913147712692939398115096307127644397242014626845724400804088084595061256420136603858426619307046607187371768077375171434832441 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G036082F02AtanDown * q11EdgeS005G036082F02AtanP6) = N3.frac (28795256229049162913147712692939398115096307127644397242014626845724400804088084595061256420136603858426619307046607187371768077375171434832441) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (28795256229049162913147712692939398115096307127644397242014626845724400804088084595061256420136603858426619307046607187371768077375171434832441 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (28795256229049162913147712692939398115096307127644397242014626845724400804088084595061256420136603858426619307046607187371768077375171434832441 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G036082F02AtanDown * q11EdgeS005G036082F02AtanP6) / (13 : Rat)) = N3.frac (28795256229049162913147712692939398115096307127644397242014626845724400804088084595061256420136603858426619307046607187371768077375171434832441) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((811194472178053193210406467140374124498930665720584311241089185028669091991017132483834456848610662003517244119443834580998514509988653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (28795256229049162913147712692939398115096307127644397242014626845724400804088084595061256420136603858426619307046607187371768077375171434832441 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (12748761247881123196487208228113144386044007058735608005494209408728094379999315829390343713301597875706608117874424113938961938424777756105568503860767102863999 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G036082F02AtanDown * q11EdgeS005G036082F02AtanH0) - ((q11EdgeS005G036082F02AtanDown * q11EdgeS005G036082F02AtanP6) / (13 : Rat))) = N3.frac (12748761247881123196487208228113144386044007058735608005494209408728094379999315829390343713301597875706608117874424113938961938424777756105568503860767102863999) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((811194472178053193210406467140374124498930665720584311241089185028669091991017132483834456848610662003517244119443834580998514509988653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (28795256229049162913147712692939398115096307127644397242014626845724400804088084595061256420136603858426619307046607187371768077375171434832441 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (12748761247881322747612875538812132499692969128764545622902603984400981541363356699487916043727841650213599664539163010410759771412586242458344713798810491680129 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G036082F02AtanDown * q11EdgeS005G036082F02AtanH0) + ((q11EdgeS005G036082F02AtanDown * q11EdgeS005G036082F02AtanP6) / (13 : Rat))) = N3.frac (12748761247881322747612875538812132499692969128764545622902603984400981541363356699487916043727841650213599664539163010410759771412586242458344713798810491680129) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((45433825741 : Int) * 1099511627776 - (90867651481 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G036082F02AtanUp - q11EdgeS005G036082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((12748761247881322747612875538812132499692969128764545622902603984400981541363356699487916043727841650213599664539163010410759771412586242458344713798810491680129 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (12748761248021941911061859408874716546909002305006991226238947609891432266609681569463052386086160838626094660380057414523123532740911696522818254610432332658049 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G036082F02AtanDown * q11EdgeS005G036082F02AtanH0) + ((q11EdgeS005G036082F02AtanDown * q11EdgeS005G036082F02AtanP6) / (13 : Rat))) + (q11EdgeS005G036082F02AtanUp - q11EdgeS005G036082F02AtanDown)) = N3.frac (12748761248021941911061859408874716546909002305006991226238947609891432266609681569463052386086160838626094660380057414523123532740911696522818254610432332658049) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G036082F02AtanSeries.lo = N3.frac (12748761247881123196487208228113144386044007058735608005494209408728094379999315829390343713301597875706608117874424113938961938424777756105568503860767102863999) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a93abcd3531c2732
  have hBridge52 : q11EdgeS005G036082F02AtanSeries.hi = N3.frac (12748761248021941911061859408874716546909002305006991226238947609891432266609681569463052386086160838626094660380057414523123532740911696522818254610432332658049) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ff198089f600d71b
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (12748761247881123196487208228113144386044007058735608005494209408728094379999315829390343713301597875706608117874424113938961938424777756105568503860767102863999 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (12748761247881123196487208228113144386044007058735608005494209408728094379999315829390343713301597875706608117874424113938961938424777756105568503860767102863999 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G036082F02AtanDown * q11EdgeS005G036082F02AtanH0) - ((q11EdgeS005G036082F02AtanDown * q11EdgeS005G036082F02AtanP6) / (13 : Rat))) = q11EdgeS005G036082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (12748761248021941911061859408874716546909002305006991226238947609891432266609681569463052386086160838626094660380057414523123532740911696522818254610432332658049 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (12748761248021941911061859408874716546909002305006991226238947609891432266609681569463052386086160838626094660380057414523123532740911696522818254610432332658049 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G036082F02AtanDown * q11EdgeS005G036082F02AtanH0) + ((q11EdgeS005G036082F02AtanDown * q11EdgeS005G036082F02AtanP6) / (13 : Rat))) + (q11EdgeS005G036082F02AtanUp - q11EdgeS005G036082F02AtanDown)) = q11EdgeS005G036082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_af3ede6eea39c475 : q11EdgeS005G036082F02AtanShifted.lo = N3.frac (12748761247881123196487208228113144386044007058735608005494209408728094379999315829390343713301597875706608117874424113938961938424777756105568503860767102863999) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G036082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bc5a99253a883890 : q11EdgeS005G036082F02AtanShifted.hi = N3.frac (12748761248021941911061859408874716546909002305006991226238947609891432266609681569463052386086160838626094660380057414523123532740911696522818254610432332658049) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G036082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082F02AtanShifted_exact : atanS q11EdgeS005G036082F02AtanReduced = q11EdgeS005G036082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G036082F02AtanReduced q11EdgeS005G036082F02AtanRatio q11EdgeS005G036082F02AtanIndex q11EdgeS005G036082F02AtanSeries q11EdgeS005G036082F02AtanShifted
    q11EdgeS005G036082F02AtanIndex_exact q11EdgeS005G036082F02AtanRatio_exact q11EdgeS005G036082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082F02AtanSeries.lo = N3.frac (12748761247881123196487208228113144386044007058735608005494209408728094379999315829390343713301597875706608117874424113938961938424777756105568503860767102863999) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a93abcd3531c2732
  have hBridge5 : q11EdgeS005G036082F02AtanSeries.hi = N3.frac (12748761248021941911061859408874716546909002305006991226238947609891432266609681569463052386086160838626094660380057414523123532740911696522818254610432332658049) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ff198089f600d71b
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (12748761247881123196487208228113144386044007058735608005494209408728094379999315829390343713301597875706608117874424113938961938424777756105568503860767102863999 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (12748761247881123196487208228113144386044007058735608005494209408728094379999315829390343713301597875706608117874424113938961938424777756105568503860767102863999 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS005G036082F02AtanSeries.lo) = N3.frac (12748761247881123196487208228113144386044007058735608005494209408728094379999315829390343713301597875706608117874424113938961938424777756105568503860767102863999) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (12748761248021941911061859408874716546909002305006991226238947609891432266609681569463052386086160838626094660380057414523123532740911696522818254610432332658049 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (12748761248021941911061859408874716546909002305006991226238947609891432266609681569463052386086160838626094660380057414523123532740911696522818254610432332658049 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS005G036082F02AtanSeries.hi) = N3.frac (12748761248021941911061859408874716546909002305006991226238947609891432266609681569463052386086160838626094660380057414523123532740911696522818254610432332658049) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS005G036082F02AtanShifted.lo = N3.frac (12748761247881123196487208228113144386044007058735608005494209408728094379999315829390343713301597875706608117874424113938961938424777756105568503860767102863999) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_af3ede6eea39c475
  have hBridge17 : q11EdgeS005G036082F02AtanShifted.hi = N3.frac (12748761248021941911061859408874716546909002305006991226238947609891432266609681569463052386086160838626094660380057414523123532740911696522818254610432332658049) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bc5a99253a883890
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (12748761247881123196487208228113144386044007058735608005494209408728094379999315829390343713301597875706608117874424113938961938424777756105568503860767102863999 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (12748761247881123196487208228113144386044007058735608005494209408728094379999315829390343713301597875706608117874424113938961938424777756105568503860767102863999 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS005G036082F02AtanSeries.lo) = q11EdgeS005G036082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (12748761248021941911061859408874716546909002305006991226238947609891432266609681569463052386086160838626094660380057414523123532740911696522818254610432332658049 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (12748761248021941911061859408874716546909002305006991226238947609891432266609681569463052386086160838626094660380057414523123532740911696522818254610432332658049 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS005G036082F02AtanSeries.hi) = q11EdgeS005G036082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS005G036082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_951cf90990e5bb23 : q11EdgeS005G036082F02AtanPositive.lo = N3.frac (4389111272327423064753942415436766891037432997093350353191346069332871051484186089160807867356632422563530764285949528669736510573542189029944881314316732483748234404192874307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G036082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2c3c770c10ec6489 : q11EdgeS005G036082F02AtanPositive.hi = N3.frac (4389111272330108968595871149400981796726546510086360618816813226389693367978666217570579608356329755042800522320457687385109404387299266791460596925264976966654451841191874749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G036082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082F02AtanPositive_exact : atanP q11EdgeS005G036082F02AtanMagnitude = q11EdgeS005G036082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G036082F02AtanMagnitude q11EdgeS005G036082F02AtanReduced q11EdgeS005G036082F02AtanShifted q11EdgeS005G036082F02AtanPositive
    q11EdgeS005G036082F02AtanReduced_exact q11EdgeS005G036082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082F02AtanMagnitude = N3.frac (1608858888049403689424429) (132961966958450000000000) := by simp only [q11EdgeS005G036082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (132961966958450000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 132961966958450000000000 < (1608858888049403689424429 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G036082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G036082F02AtanShifted.lo = N3.frac (12748761247881123196487208228113144386044007058735608005494209408728094379999315829390343713301597875706608117874424113938961938424777756105568503860767102863999) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_af3ede6eea39c475
  have hBridge24 : q11EdgeS005G036082F02AtanShifted.hi = N3.frac (12748761248021941911061859408874716546909002305006991226238947609891432266609681569463052386086160838626094660380057414523123532740911696522818254610432332658049) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bc5a99253a883890
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (12748761248021941911061859408874716546909002305006991226238947609891432266609681569463052386086160838626094660380057414523123532740911696522818254610432332658049 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4389111272327423064753942415436766891037432997093350353191346069332871051484186089160807867356632422563530764285949528669736510573542189029944881314316732483748234404192874307 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G036082F02AtanShifted.hi) = N3.frac (4389111272327423064753942415436766891037432997093350353191346069332871051484186089160807867356632422563530764285949528669736510573542189029944881314316732483748234404192874307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (12748761247881123196487208228113144386044007058735608005494209408728094379999315829390343713301597875706608117874424113938961938424777756105568503860767102863999 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4389111272330108968595871149400981796726546510086360618816813226389693367978666217570579608356329755042800522320457687385109404387299266791460596925264976966654451841191874749 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G036082F02AtanShifted.lo) = N3.frac (4389111272330108968595871149400981796726546510086360618816813226389693367978666217570579608356329755042800522320457687385109404387299266791460596925264976966654451841191874749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G036082F02AtanPositive.lo = N3.frac (4389111272327423064753942415436766891037432997093350353191346069332871051484186089160807867356632422563530764285949528669736510573542189029944881314316732483748234404192874307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_951cf90990e5bb23
  have hBridge46 : q11EdgeS005G036082F02AtanPositive.hi = N3.frac (4389111272330108968595871149400981796726546510086360618816813226389693367978666217570579608356329755042800522320457687385109404387299266791460596925264976966654451841191874749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2c3c770c10ec6489
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4389111272327423064753942415436766891037432997093350353191346069332871051484186089160807867356632422563530764285949528669736510573542189029944881314316732483748234404192874307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4389111272327423064753942415436766891037432997093350353191346069332871051484186089160807867356632422563530764285949528669736510573542189029944881314316732483748234404192874307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G036082F02AtanShifted.hi) = q11EdgeS005G036082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4389111272330108968595871149400981796726546510086360618816813226389693367978666217570579608356329755042800522320457687385109404387299266791460596925264976966654451841191874749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4389111272330108968595871149400981796726546510086360618816813226389693367978666217570579608356329755042800522320457687385109404387299266791460596925264976966654451841191874749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G036082F02AtanShifted.lo) = q11EdgeS005G036082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G036082F02AtanValue_exact : atanI q11EdgeS005G036082F02AtanArgument = q11EdgeS005G036082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G036082F02AtanArgument q11EdgeS005G036082F02AtanMagnitude q11EdgeS005G036082F02AtanPositive q11EdgeS005G036082F02AtanValue
    q11EdgeS005G036082F02AtanMagnitude_exact q11EdgeS005G036082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082F02AtanArgument = N3.frac (1608858888049403689424429) (132961966958450000000000) := by simp only [q11EdgeS005G036082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (132961966958450000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 132961966958450000000000 ≤ (1608858888049403689424429 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G036082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G036082F02AtanPositive.lo = N3.frac (4389111272327423064753942415436766891037432997093350353191346069332871051484186089160807867356632422563530764285949528669736510573542189029944881314316732483748234404192874307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_951cf90990e5bb23
  have hBridge10 : q11EdgeS005G036082F02AtanPositive.hi = N3.frac (4389111272330108968595871149400981796726546510086360618816813226389693367978666217570579608356329755042800522320457687385109404387299266791460596925264976966654451841191874749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2c3c770c10ec6489
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1636447205562 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4389111272327423064753942415436766891037432997093350353191346069332871051484186089160807867356632422563530764285949528669736510573542189029944881314316732483748234404192874307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 927240343649716608977485004856877393226593866004221229995701364467575222131642549061876144320162293494104584013397410460108132912748498495445629201797494720112748749737951232 rfl
  have hInt13 : (4389111272327423064753942415436766891037432997093350353191346069332871051484186089160807867356632422563530764285949528669736510573542189029944881314316732483748234404192874307 : Int) * 1099511627776 < ((1636447205562 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2021757255003917601717397593015106683005378953275975838849795829050231715049328757432461881856244761683129229717121457512095693509439652106298041303471343679887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS005G036082F02AtanPositive.lo) = N3.frac (1636447205562) 1099511627776 := root129_rdn_cert (1636447205562 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1636447205564 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4389111272330108968595871149400981796726546510086360618816813226389693367978666217570579608356329755042800522320457687385109404387299266791460596925264976966654451841191874749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 931425250284956878663390695104414990377063914859556777123954705798668391664300533750229675750720670648590738975090094479549458295715148292900576986355197625878453218101428223 rfl
  have hInt17 : (4389111272330108968595871149400981796726546510086360618816813226389693367978666217570579608356329755042800522320457687385109404387299266791460596925264976966654451841191874749 : Int) * 1099511627776 ≤ (1636447205564 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2017572348368677332031491902767569085854908904420640291721542487719138545516670772744108350425686384528643074755428773492654368126473002308843093518913640774121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS005G036082F02AtanPositive.hi) = N3.frac (1636447205564) 1099511627776 := root129_rup_cert (1636447205564 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G036082F02AtanValue.lo = N3.frac (818223602781) (549755813888) := by simp only [q11EdgeS005G036082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G036082F02AtanValue.hi = N3.frac (409111801391) (274877906944) := by simp only [q11EdgeS005G036082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1636447205562 : Int) * 549755813888 = (818223602781 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G036082F02AtanPositive.lo) = q11EdgeS005G036082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1636447205564 : Int) * 274877906944 = (409111801391 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G036082F02AtanPositive.hi) = q11EdgeS005G036082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G036082F02 : EV := ⟨⟨((-14698076769 : Rat) / 549755813888), ((-14698076451 : Rat) / 549755813888)⟩, ⟨((1903717985405 : Rat) / 2199023255552), ((1903717985941 : Rat) / 2199023255552)⟩, ⟨((818223602781 : Rat) / 549755813888), ((409111801391 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS005G036082F02AtU_exact : edge q11EdgeS005G036082F02U q11EdgeS005G036082Y = q11EdgeS005G036082F02 := by
  refine q11Edge082_exact q11EdgeS005G036082F02U q11EdgeS005G036082Y q11EdgeS005G036082F02LogArgument q11EdgeS005G036082F02AtanArgument q11EdgeS005G036082F02LogValue q11EdgeS005G036082F02AtanValue q11EdgeS005G036082F02
    q11EdgeS005G036082F02LogArgument_exact q11EdgeS005G036082F02AtanArgument_exact q11EdgeS005G036082F02LogValue_exact q11EdgeS005G036082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082F02U = N3.frac (1608858888049403689424429) (679239036534770486605000) := by simp only [q11EdgeS005G036082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 679239036534770486605000 ≤ (1608858888049403689424429 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G036082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (135847807306954097321 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 135847807306954097321 ≤ (26592393391690000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G036082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G036082F02LogValue.lo = N3.frac (1903717985405) (1099511627776) := by simp only [q11EdgeS005G036082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G036082F02LogValue.hi = N3.frac (1903717985941) (1099511627776) := by simp only [q11EdgeS005G036082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (1903717985405 : Int) * (2199023255552 : Int) = (1903717985405 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082F02LogValue.lo) = N3.frac (1903717985405) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (1903717985941 : Int) * (2199023255552 : Int) = (1903717985941 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082F02LogValue.hi) = N3.frac (1903717985941) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G036082F02AtanValue.lo = N3.frac (818223602781) (549755813888) := by simp only [q11EdgeS005G036082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G036082F02AtanValue.hi = N3.frac (409111801391) (274877906944) := by simp only [q11EdgeS005G036082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((1903717985405 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-295305270147 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082F02LogValue.lo) - (1 : Rat)) = N3.frac (-295305270147) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1493662437418694864299254307880960000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1608858888049403689424429 : Int) * (-295305270147 : Int) * (1493662437418694864299254307880960000 : Int) = (-475104508563831186387739492786221063 : Int) * 679239036534770486605000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G036082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082F02LogValue.lo) - (1 : Rat))) = N3.frac (-475104508563831186387739492786221063) (1493662437418694864299254307880960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (583461889616677681366896214016 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (26592393391690000000 : Int) * (818223602781 : Int) * (583461889616677681366896214016 : Int) = (169988468183736311767889765625 : Int) * 135847807306954097321 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G036082Y * q11EdgeS005G036082F02AtanValue.lo) = N3.frac (169988468183736311767889765625) (583461889616677681366896214016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1493662437418694864299254307880960000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (583461889616677681366896214016 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (1493662437418694864299254307880960000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-475104508563831186387739492786221063 : Int) * 583461889616677681366896214016 + (169988468183736311767889765625 : Int) * 1493662437418694864299254307880960000) * (1493662437418694864299254307880960000 : Int) = (-39934030013466228261941692786221063 : Int) * 1493662437418694864299254307880960000 * 583461889616677681366896214016 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G036082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G036082Y * q11EdgeS005G036082F02AtanValue.lo)) = N3.frac (-39934030013466228261941692786221063) (1493662437418694864299254307880960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((1903717985941 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-295305269611 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082F02LogValue.hi) - (1 : Rat)) = N3.frac (-295305269611) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (1493662437418694864299254307880960000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (1608858888049403689424429 : Int) * (-295305269611 : Int) * (1493662437418694864299254307880960000 : Int) = (-475104507701482822393259115254727119 : Int) * 679239036534770486605000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G036082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082F02LogValue.hi) - (1 : Rat))) = N3.frac (-475104507701482822393259115254727119) (1493662437418694864299254307880960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (291730944808338840683448107008 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (26592393391690000000 : Int) * (409111801391 : Int) * (291730944808338840683448107008 : Int) = (84994234091972032420631171875 : Int) * 135847807306954097321 * 274877906944 := by decide +kernel
  have hBridge72 : (q11EdgeS005G036082Y * q11EdgeS005G036082F02AtanValue.hi) = N3.frac (84994234091972032420631171875) (291730944808338840683448107008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1493662437418694864299254307880960000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (291730944808338840683448107008 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1493662437418694864299254307880960000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-475104507701482822393259115254727119 : Int) * 291730944808338840683448107008 + (84994234091972032420631171875 : Int) * 1493662437418694864299254307880960000) * (1493662437418694864299254307880960000 : Int) = (-39934029150586016399627515254727119 : Int) * 1493662437418694864299254307880960000 * 291730944808338840683448107008 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G036082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G036082Y * q11EdgeS005G036082F02AtanValue.hi)) = N3.frac (-39934029150586016399627515254727119) (1493662437418694864299254307880960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1493662437418694864299254307880960000 : Nat) := by decide +kernel
  have hInt79 : (-29396153538 : Int) * 1493662437418694864299254307880960000 ≤ (-39934030013466228261941692786221063 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-39934030013466228261941692786221063 : Int) * 1099511627776 < ((-29396153538 : Int)+1) * 1493662437418694864299254307880960000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G036082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G036082Y * q11EdgeS005G036082F02AtanValue.lo))) = N3.frac (-29396153538) 1099511627776 := root129_rdn_cert (-29396153538 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1493662437418694864299254307880960000 : Nat) := by decide +kernel
  have hInt83 : ((-29396152902 : Int)-1) * 1493662437418694864299254307880960000 < (-39934029150586016399627515254727119 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-39934029150586016399627515254727119 : Int) * 1099511627776 ≤ (-29396152902 : Int) * 1493662437418694864299254307880960000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G036082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G036082Y * q11EdgeS005G036082F02AtanValue.hi))) = N3.frac (-29396152902) 1099511627776 := root129_rup_cert (-29396152902 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G036082F02.g.lo = N3.frac (-14698076769) (549755813888) := by simp only [q11EdgeS005G036082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-29396153538 : Int) * 549755813888 = (-14698076769 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G036082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G036082Y * q11EdgeS005G036082F02AtanValue.lo))) = q11EdgeS005G036082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G036082F02.g.hi = N3.frac (-14698076451) (549755813888) := by simp only [q11EdgeS005G036082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-29396152902 : Int) * 549755813888 = (-14698076451 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G036082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G036082Y * q11EdgeS005G036082F02AtanValue.hi))) = q11EdgeS005G036082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G036082F02.l.lo = N3.frac (1903717985405) (2199023255552) := by simp only [q11EdgeS005G036082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1903717985405 : Int) * 2199023255552 = (1903717985405 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082F02LogValue.lo) = q11EdgeS005G036082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G036082F02.l.hi = N3.frac (1903717985941) (2199023255552) := by simp only [q11EdgeS005G036082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1903717985941 : Int) * 2199023255552 = (1903717985941 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082F02LogValue.hi) = q11EdgeS005G036082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G036082F02.a.lo = N3.frac (818223602781) (549755813888) := by simp only [q11EdgeS005G036082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (818223602781 : Int) * 549755813888 = (818223602781 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G036082F02AtanValue.lo = q11EdgeS005G036082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G036082F02.a.hi = N3.frac (409111801391) (274877906944) := by simp only [q11EdgeS005G036082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (409111801391 : Int) * 274877906944 = (409111801391 : Int) * 274877906944 := by decide +kernel
  have hBridge115 : q11EdgeS005G036082F02AtanValue.hi = q11EdgeS005G036082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G036082F02_exact : edge (q11EdgeS005G036082X + frequencyEdge 2) q11EdgeS005G036082Y = q11EdgeS005G036082F02 := by
  rw [q11EdgeS005G036082F02U_exact]
  exact q11EdgeS005G036082F02AtU_exact

end Li2Lean.P0.Q11Data
end
