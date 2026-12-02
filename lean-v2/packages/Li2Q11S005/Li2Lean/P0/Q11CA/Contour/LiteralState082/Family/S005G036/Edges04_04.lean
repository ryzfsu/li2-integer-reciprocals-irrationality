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

def q11EdgeS005G036082P04U : Rat := ((-598667980688600392041821 : Rat) / 679239036534770486605000)
def q11EdgeS005G036082P04LogArgument : Rat := ((376082235759226361479967009603309577989412996041 : Rat) / 461365668752683275891641698903748484426025000000)
def q11EdgeS005G036082P04AtanArgument : Rat := ((-598667980688600392041821 : Rat) / 132961966958450000000000)
theorem q11EdgeS005G036082P04U_exact : q11EdgeS005G036082X - pinnedEdge 4 = q11EdgeS005G036082P04U := by
  have hBridge1 : q11EdgeS005G036082X = N3.frac (-89238703287522527088071) (679239036534770486605000) := by simp only [q11EdgeS005G036082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-89238703287522527088071 : Int) * 32 - (24 : Int) * 679239036534770486605000) * (679239036534770486605000 : Int) = (-598667980688600392041821 : Int) * 679239036534770486605000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G036082X - pinnedEdge 4) = N3.frac (-598667980688600392041821) (679239036534770486605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G036082P04U = N3.frac (-598667980688600392041821) (679239036534770486605000) := by simp only [q11EdgeS005G036082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-598667980688600392041821 : Int) * 679239036534770486605000 = (-598667980688600392041821 : Int) * 679239036534770486605000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G036082X - pinnedEdge 4) = q11EdgeS005G036082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G036082P04LogArgument_exact : q11EdgeS005G036082P04U ^ 2 + q11EdgeS005G036082Y ^ 2 = q11EdgeS005G036082P04LogArgument := by
  have hBridge1 : q11EdgeS005G036082P04U = N3.frac (-598667980688600392041821) (679239036534770486605000) := by simp only [q11EdgeS005G036082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (461365668752683275891641698903748484426025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-598667980688600392041821 : Int) * (-598667980688600392041821 : Int) * (461365668752683275891641698903748484426025000000 : Int) = (358403351101766411935940607103309577989412996041 : Int) * 679239036534770486605000 * 679239036534770486605000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082P04U * q11EdgeS005G036082P04U) = N3.frac (358403351101766411935940607103309577989412996041) (461365668752683275891641698903748484426025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P04U ^ 2) = (q11EdgeS005G036082P04U * q11EdgeS005G036082P04U) := pow_two q11EdgeS005G036082P04U
  have hBridge8 : (q11EdgeS005G036082P04U ^ 2) = N3.frac (358403351101766411935940607103309577989412996041) (461365668752683275891641698903748484426025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((358403351101766411935940607103309577989412996041 : Int) * 18454626750107331035665667956149939377041 + (707155386298397981761056100000000000000 : Int) * 461365668752683275891641698903748484426025000000) * (461365668752683275891641698903748484426025000000 : Int) = (376082235759226361479967009603309577989412996041 : Int) * 461365668752683275891641698903748484426025000000 * 18454626750107331035665667956149939377041 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G036082P04U ^ 2) + (q11EdgeS005G036082Y ^ 2)) = N3.frac (376082235759226361479967009603309577989412996041) (461365668752683275891641698903748484426025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G036082P04LogArgument = N3.frac (376082235759226361479967009603309577989412996041) (461365668752683275891641698903748484426025000000) := by simp only [q11EdgeS005G036082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (461365668752683275891641698903748484426025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (461365668752683275891641698903748484426025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (376082235759226361479967009603309577989412996041 : Int) * 461365668752683275891641698903748484426025000000 = (376082235759226361479967009603309577989412996041 : Int) * 461365668752683275891641698903748484426025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G036082P04U ^ 2) + (q11EdgeS005G036082Y ^ 2)) = q11EdgeS005G036082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G036082P04AtanArgument_exact : q11EdgeS005G036082P04U / q11EdgeS005G036082Y = q11EdgeS005G036082P04AtanArgument := by
  have hBridge1 : q11EdgeS005G036082P04U = N3.frac (-598667980688600392041821) (679239036534770486605000) := by simp only [q11EdgeS005G036082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082Y = N3.frac (26592393391690000000) (135847807306954097321) := by simp only [q11EdgeS005G036082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (132961966958450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (26592393391690000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-598667980688600392041821 : Int) * 135847807306954097321 * (132961966958450000000000 : Int) = (-598667980688600392041821 : Int) * 679239036534770486605000 * (26592393391690000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082P04U / q11EdgeS005G036082Y) = N3.frac (-598667980688600392041821) (132961966958450000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G036082P04AtanArgument = N3.frac (-598667980688600392041821) (132961966958450000000000) := by simp only [q11EdgeS005G036082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (132961966958450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (132961966958450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-598667980688600392041821 : Int) * 132961966958450000000000 = (-598667980688600392041821 : Int) * 132961966958450000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G036082P04U / q11EdgeS005G036082Y) = q11EdgeS005G036082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G036082P04LogK : Int := 0
def q11EdgeS005G036082P04LogDown : Rat := ((896266929299 : Rat) / 1099511627776)
def q11EdgeS005G036082P04LogUp : Rat := ((224066732325 : Rat) / 274877906944)
def q11EdgeS005G036082P04LogY : Rat := ((-203244698477 : Rat) / 1995778557075)
theorem q11EdgeS005G036082P04LogK_exact : logRed q11EdgeS005G036082P04LogArgument = q11EdgeS005G036082P04LogK := by
  have hBridge1 : q11EdgeS005G036082P04LogArgument = N3.frac (376082235759226361479967009603309577989412996041) (461365668752683275891641698903748484426025000000) := by simp only [q11EdgeS005G036082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (461365668752683275891641698903748484426025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-39138179840552337264419605698870176388151018439 : Int) * 376082235759226361479967009603309577989412996041 + (31903488219605413904930730773334802088425283777 : Int) * 461365668752683275891641698903748484426025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G036082P04LogArgument.num = (376082235759226361479967009603309577989412996041 : Int) ∧ q11EdgeS005G036082P04LogArgument.den = (461365668752683275891641698903748484426025000000 : Nat) := N3.canonical hInt2 (-39138179840552337264419605698870176388151018439) (31903488219605413904930730773334802088425283777) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 158 ≤ 376082235759226361479967009603309577989412996041 := by decide +kernel
  have hInt6 : (376082235759226361479967009603309577989412996041 : Nat) < 2 ^ (158 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 376082235759226361479967009603309577989412996041 = 158 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 158 ≤ 461365668752683275891641698903748484426025000000 := by decide +kernel
  have hInt9 : (461365668752683275891641698903748484426025000000 : Nat) < 2 ^ (158 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 461365668752683275891641698903748484426025000000 = 158 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (461365668752683275891641698903748484426025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (461365668752683275891641698903748484426025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (376082235759226361479967009603309577989412996041 : Int) * 1 * (461365668752683275891641698903748484426025000000 : Int) = (376082235759226361479967009603309577989412996041 : Int) * 461365668752683275891641698903748484426025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G036082P04LogArgument / pow2z (0 : Int)) = N3.frac (376082235759226361479967009603309577989412996041) (461365668752683275891641698903748484426025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (461365668752683275891641698903748484426025000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (376082235759226361479967009603309577989412996041 : Int) * 3 ≤ (4 : Int) * 461365668752683275891641698903748484426025000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G036082P04LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (461365668752683275891641698903748484426025000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 461365668752683275891641698903748484426025000000 ≤ (376082235759226361479967009603309577989412996041 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G036082P04LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (158 : Int) - 158 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G036082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G036082P04LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 376082235759226361479967009603309577989412996041 : Int) - (Nat.log2 461365668752683275891641698903748484426025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G036082P04LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G036082P04LogDown_exact : rdn (q11EdgeS005G036082P04LogArgument / pow2z q11EdgeS005G036082P04LogK) = q11EdgeS005G036082P04LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G036082P04LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G036082P04LogK]
  have hBridge8 : pow2z q11EdgeS005G036082P04LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082P04LogArgument = N3.frac (376082235759226361479967009603309577989412996041) (461365668752683275891641698903748484426025000000) := by simp only [q11EdgeS005G036082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (461365668752683275891641698903748484426025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (461365668752683275891641698903748484426025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (376082235759226361479967009603309577989412996041 : Int) * 1 * (461365668752683275891641698903748484426025000000 : Int) = (376082235759226361479967009603309577989412996041 : Int) * 461365668752683275891641698903748484426025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082P04LogArgument / pow2z q11EdgeS005G036082P04LogK) = N3.frac (376082235759226361479967009603309577989412996041) (461365668752683275891641698903748484426025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (461365668752683275891641698903748484426025000000 : Nat) := by decide +kernel
  have hInt17 : (896266929299 : Int) * 461365668752683275891641698903748484426025000000 ≤ (376082235759226361479967009603309577989412996041 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (376082235759226361479967009603309577989412996041 : Int) * 1099511627776 < ((896266929299 : Int)+1) * 461365668752683275891641698903748484426025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G036082P04LogArgument / pow2z q11EdgeS005G036082P04LogK)) = N3.frac (896266929299) 1099511627776 := root129_rdn_cert (896266929299 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G036082P04LogDown = N3.frac (896266929299) (1099511627776) := by simp only [q11EdgeS005G036082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (896266929299 : Int) * 1099511627776 = (896266929299 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G036082P04LogArgument / pow2z q11EdgeS005G036082P04LogK)) = q11EdgeS005G036082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G036082P04LogUp_exact : rup (q11EdgeS005G036082P04LogArgument / pow2z q11EdgeS005G036082P04LogK) = q11EdgeS005G036082P04LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G036082P04LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G036082P04LogK]
  have hBridge8 : pow2z q11EdgeS005G036082P04LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082P04LogArgument = N3.frac (376082235759226361479967009603309577989412996041) (461365668752683275891641698903748484426025000000) := by simp only [q11EdgeS005G036082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (461365668752683275891641698903748484426025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (461365668752683275891641698903748484426025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (376082235759226361479967009603309577989412996041 : Int) * 1 * (461365668752683275891641698903748484426025000000 : Int) = (376082235759226361479967009603309577989412996041 : Int) * 461365668752683275891641698903748484426025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082P04LogArgument / pow2z q11EdgeS005G036082P04LogK) = N3.frac (376082235759226361479967009603309577989412996041) (461365668752683275891641698903748484426025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (461365668752683275891641698903748484426025000000 : Nat) := by decide +kernel
  have hInt17 : ((896266929300 : Int)-1) * 461365668752683275891641698903748484426025000000 < (376082235759226361479967009603309577989412996041 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (376082235759226361479967009603309577989412996041 : Int) * 1099511627776 ≤ (896266929300 : Int) * 461365668752683275891641698903748484426025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G036082P04LogArgument / pow2z q11EdgeS005G036082P04LogK)) = N3.frac (896266929300) 1099511627776 := root129_rup_cert (896266929300 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G036082P04LogUp = N3.frac (224066732325) (274877906944) := by simp only [q11EdgeS005G036082P04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (896266929300 : Int) * 274877906944 = (224066732325 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G036082P04LogArgument / pow2z q11EdgeS005G036082P04LogK)) = q11EdgeS005G036082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G036082P04LogY_exact : logCoordinate q11EdgeS005G036082P04LogDown = q11EdgeS005G036082P04LogY := by
  have hBridge1 : q11EdgeS005G036082P04LogDown = N3.frac (896266929299) (1099511627776) := by simp only [q11EdgeS005G036082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((896266929299 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-203244698477 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G036082P04LogDown - (1 : Rat)) = N3.frac (-203244698477) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((896266929299 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1995778557075 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G036082P04LogDown + (1 : Rat)) = N3.frac (1995778557075) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1995778557075 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1995778557075 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-203244698477 : Int) * 1099511627776 * (1995778557075 : Int) = (-203244698477 : Int) * 1099511627776 * (1995778557075 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G036082P04LogDown - (1 : Rat)) / (q11EdgeS005G036082P04LogDown + (1 : Rat))) = N3.frac (-203244698477) (1995778557075) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G036082P04LogDown = ((q11EdgeS005G036082P04LogDown - (1 : Rat)) / (q11EdgeS005G036082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G036082P04LogDown = N3.frac (-203244698477) (1995778557075) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G036082P04LogY = N3.frac (-203244698477) (1995778557075) := by simp only [q11EdgeS005G036082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1995778557075 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1995778557075 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-203244698477 : Int) * 1995778557075 = (-203244698477 : Int) * 1995778557075 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G036082P04LogDown = q11EdgeS005G036082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G036082P04LogH0 : Rat := ((25822668193839345550467804568930364116815571296381537000403712477935094744981102776608041522718541715277789352842072442969556 : Rat) / 25733152420783893951896507968578921158008866716211739999155201869963895989081893066558392417841595521972064894771575927734375)
def q11EdgeS005G036082P04LogH1 : Rat := ((2167010992720662181391656681965658539061930793773939571155174232682917615515730078845689243830949989 : Rat) / 6460532090071506855041047216941046063716138725440940718596223535755807709361411696546252288818359375)
def q11EdgeS005G036082P04LogH2 : Rat := ((326817150807792033504205018979643486589737803042691325613547480893906323616 : Rat) / 1621972862257357975359811362624527420046127316550169558881032530486083984375)
def q11EdgeS005G036082P04LogH3 : Rat := ((58646132962751955870145625173531119339315511167629 : Rat) / 407210416916326780681364958308121795852047124609375)
def q11EdgeS005G036082P04LogH4 : Rat := ((1636526970548708117525468 : Rat) / 14604817512561353119370625)
def q11EdgeS005G036082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G036082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G036082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G036082P04LogP1 : Rat := ((41308407459006646119529 : Rat) / 3983132048880369032555625)
def q11EdgeS005G036082P04LogP2 : Rat := ((1706384526799315917908050342504526793755181841 : Rat) / 15865340918817926520053180193822927111118719140625)
def q11EdgeS005G036082P04LogP3 : Rat := ((70488027314770387894937882801847348602629542654960632088278416272889 : Rat) / 63193747880156804234797845297059509871927038307149463333027241447509765625)
def q11EdgeS005G036082P04LogP4 : Rat := ((2911748153300125304046472727178638285859366697722759244970986349601363038313431438976149281 : Rat) / 251709042470318448897703138322378418066862547744452235789463254639836664001093962203100738525390625)
def q11EdgeS005G036082P04LogP5 : Rat := ((120279679134531723401573134534607504118171705358210303330578008232505893575849932073941421954267468936501673408649 : Rat) / 1002590354056515348775188622152425499662683118813444415551501371557034908665528301294482821474347877479431099796295166015625)
def q11EdgeS005G036082P04LogP6 : Rat := ((4968561994727816300558106388048560338271209490321314489886257573490464228693471496539747226061058616254088809570006591345473402116406321 : Rat) / 3993449771140822588960687304507295282203805091988016266932426064160382466575560794640511495306449991577846945816015444087185083565771579742431640625)
theorem q11EdgeS005G036082P04LogH6_exact : hsum (q11EdgeS005G036082P04LogY ^ 2) 6 0 = q11EdgeS005G036082P04LogH6 := by
  have hBridge1 : q11EdgeS005G036082P04LogY = N3.frac (-203244698477) (1995778557075) := by simp only [q11EdgeS005G036082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1995778557075 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1995778557075 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3983132048880369032555625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-203244698477 : Int) * (-203244698477 : Int) * (3983132048880369032555625 : Int) = (41308407459006646119529 : Int) * 1995778557075 * 1995778557075 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082P04LogY * q11EdgeS005G036082P04LogY) = N3.frac (41308407459006646119529) (3983132048880369032555625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P04LogY ^ 2) = (q11EdgeS005G036082P04LogY * q11EdgeS005G036082P04LogY) := pow_two q11EdgeS005G036082P04LogY
  have hBridge8 : (q11EdgeS005G036082P04LogY ^ 2) = N3.frac (41308407459006646119529) (3983132048880369032555625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082P04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G036082P04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G036082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G036082P04LogH5_exact : hsum (q11EdgeS005G036082P04LogY ^ 2) 5 1 = q11EdgeS005G036082P04LogH5 := by
  have hBridge1 : q11EdgeS005G036082P04LogY = N3.frac (-203244698477) (1995778557075) := by simp only [q11EdgeS005G036082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1995778557075 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1995778557075 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3983132048880369032555625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-203244698477 : Int) * (-203244698477 : Int) * (3983132048880369032555625 : Int) = (41308407459006646119529 : Int) * 1995778557075 * 1995778557075 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082P04LogY * q11EdgeS005G036082P04LogY) = N3.frac (41308407459006646119529) (3983132048880369032555625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P04LogY ^ 2) = (q11EdgeS005G036082P04LogY * q11EdgeS005G036082P04LogY) := pow_two q11EdgeS005G036082P04LogY
  have hBridge8 : (q11EdgeS005G036082P04LogY ^ 2) = N3.frac (41308407459006646119529) (3983132048880369032555625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082P04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G036082P04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G036082P04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G036082P04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3983132048880369032555625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (41308407459006646119529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3983132048880369032555625 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G036082P04LogY ^ 2) * q11EdgeS005G036082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G036082P04LogY ^ 2) * q11EdgeS005G036082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G036082P04LogY ^ 2) * q11EdgeS005G036082P04LogH6)) = q11EdgeS005G036082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G036082P04LogY ^ 2) 5 0 q11EdgeS005G036082P04LogH6 q11EdgeS005G036082P04LogH5 q11EdgeS005G036082P04LogH6_exact hBridge32
theorem q11EdgeS005G036082P04LogH4_exact : hsum (q11EdgeS005G036082P04LogY ^ 2) 4 2 = q11EdgeS005G036082P04LogH4 := by
  have hBridge1 : q11EdgeS005G036082P04LogY = N3.frac (-203244698477) (1995778557075) := by simp only [q11EdgeS005G036082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1995778557075 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1995778557075 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3983132048880369032555625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-203244698477 : Int) * (-203244698477 : Int) * (3983132048880369032555625 : Int) = (41308407459006646119529 : Int) * 1995778557075 * 1995778557075 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082P04LogY * q11EdgeS005G036082P04LogY) = N3.frac (41308407459006646119529) (3983132048880369032555625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P04LogY ^ 2) = (q11EdgeS005G036082P04LogY * q11EdgeS005G036082P04LogY) := pow_two q11EdgeS005G036082P04LogY
  have hBridge8 : (q11EdgeS005G036082P04LogY ^ 2) = N3.frac (41308407459006646119529) (3983132048880369032555625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082P04LogH4 = N3.frac (1636526970548708117525468) (14604817512561353119370625) := by simp only [q11EdgeS005G036082P04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G036082P04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G036082P04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3983132048880369032555625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (43814452537684059358111875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (41308407459006646119529 : Int) * (1 : Int) * (43814452537684059358111875 : Int) = (41308407459006646119529 : Int) * 3983132048880369032555625 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G036082P04LogY ^ 2) * q11EdgeS005G036082P04LogH5) = N3.frac (41308407459006646119529) (43814452537684059358111875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (43814452537684059358111875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (14604817512561353119370625 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 43814452537684059358111875 + (41308407459006646119529 : Int) * 9) * (14604817512561353119370625 : Int) = (1636526970548708117525468 : Int) * 9 * 43814452537684059358111875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G036082P04LogY ^ 2) * q11EdgeS005G036082P04LogH5)) = N3.frac (1636526970548708117525468) (14604817512561353119370625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14604817512561353119370625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (14604817512561353119370625 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1636526970548708117525468 : Int) * 14604817512561353119370625 = (1636526970548708117525468 : Int) * 14604817512561353119370625 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G036082P04LogY ^ 2) * q11EdgeS005G036082P04LogH5)) = q11EdgeS005G036082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G036082P04LogY ^ 2) 4 1 q11EdgeS005G036082P04LogH5 q11EdgeS005G036082P04LogH4 q11EdgeS005G036082P04LogH5_exact hBridge32
theorem q11EdgeS005G036082P04LogH3_exact : hsum (q11EdgeS005G036082P04LogY ^ 2) 3 3 = q11EdgeS005G036082P04LogH3 := by
  have hBridge1 : q11EdgeS005G036082P04LogY = N3.frac (-203244698477) (1995778557075) := by simp only [q11EdgeS005G036082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1995778557075 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1995778557075 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3983132048880369032555625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-203244698477 : Int) * (-203244698477 : Int) * (3983132048880369032555625 : Int) = (41308407459006646119529 : Int) * 1995778557075 * 1995778557075 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082P04LogY * q11EdgeS005G036082P04LogY) = N3.frac (41308407459006646119529) (3983132048880369032555625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P04LogY ^ 2) = (q11EdgeS005G036082P04LogY * q11EdgeS005G036082P04LogY) := pow_two q11EdgeS005G036082P04LogY
  have hBridge8 : (q11EdgeS005G036082P04LogY ^ 2) = N3.frac (41308407459006646119529) (3983132048880369032555625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082P04LogH3 = N3.frac (58646132962751955870145625173531119339315511167629) (407210416916326780681364958308121795852047124609375) := by simp only [q11EdgeS005G036082P04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G036082P04LogH4 = N3.frac (1636526970548708117525468) (14604817512561353119370625) := by simp only [q11EdgeS005G036082P04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3983132048880369032555625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (14604817512561353119370625 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (58172916702332397240194994044017399407435303515625 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (41308407459006646119529 : Int) * (1636526970548708117525468 : Int) * (58172916702332397240194994044017399407435303515625 : Int) = (67602322917079804278661589930531418840029664572 : Int) * 3983132048880369032555625 * 14604817512561353119370625 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G036082P04LogY ^ 2) * q11EdgeS005G036082P04LogH4) = N3.frac (67602322917079804278661589930531418840029664572) (58172916702332397240194994044017399407435303515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (58172916702332397240194994044017399407435303515625 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (407210416916326780681364958308121795852047124609375 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 58172916702332397240194994044017399407435303515625 + (67602322917079804278661589930531418840029664572 : Int) * 7) * (407210416916326780681364958308121795852047124609375 : Int) = (58646132962751955870145625173531119339315511167629 : Int) * 7 * 58172916702332397240194994044017399407435303515625 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G036082P04LogY ^ 2) * q11EdgeS005G036082P04LogH4)) = N3.frac (58646132962751955870145625173531119339315511167629) (407210416916326780681364958308121795852047124609375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (407210416916326780681364958308121795852047124609375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (407210416916326780681364958308121795852047124609375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (58646132962751955870145625173531119339315511167629 : Int) * 407210416916326780681364958308121795852047124609375 = (58646132962751955870145625173531119339315511167629 : Int) * 407210416916326780681364958308121795852047124609375 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G036082P04LogY ^ 2) * q11EdgeS005G036082P04LogH4)) = q11EdgeS005G036082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G036082P04LogY ^ 2) 3 2 q11EdgeS005G036082P04LogH4 q11EdgeS005G036082P04LogH3 q11EdgeS005G036082P04LogH4_exact hBridge32
theorem q11EdgeS005G036082P04LogH2_exact : hsum (q11EdgeS005G036082P04LogY ^ 2) 2 4 = q11EdgeS005G036082P04LogH2 := by
  have hBridge1 : q11EdgeS005G036082P04LogY = N3.frac (-203244698477) (1995778557075) := by simp only [q11EdgeS005G036082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1995778557075 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1995778557075 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3983132048880369032555625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-203244698477 : Int) * (-203244698477 : Int) * (3983132048880369032555625 : Int) = (41308407459006646119529 : Int) * 1995778557075 * 1995778557075 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082P04LogY * q11EdgeS005G036082P04LogY) = N3.frac (41308407459006646119529) (3983132048880369032555625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P04LogY ^ 2) = (q11EdgeS005G036082P04LogY * q11EdgeS005G036082P04LogY) := pow_two q11EdgeS005G036082P04LogY
  have hBridge8 : (q11EdgeS005G036082P04LogY ^ 2) = N3.frac (41308407459006646119529) (3983132048880369032555625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082P04LogH2 = N3.frac (326817150807792033504205018979643486589737803042691325613547480893906323616) (1621972862257357975359811362624527420046127316550169558881032530486083984375) := by simp only [q11EdgeS005G036082P04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G036082P04LogH3 = N3.frac (58646132962751955870145625173531119339315511167629) (407210416916326780681364958308121795852047124609375) := by simp only [q11EdgeS005G036082P04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3983132048880369032555625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (407210416916326780681364958308121795852047124609375 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1621972862257357975359811362624527420046127316550169558881032530486083984375 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (41308407459006646119529 : Int) * (58646132962751955870145625173531119339315511167629 : Int) * (1621972862257357975359811362624527420046127316550169558881032530486083984375 : Int) = (2422578356320438432242746454738002580512339732657413837340974796689526741 : Int) * 3983132048880369032555625 * 407210416916326780681364958308121795852047124609375 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G036082P04LogY ^ 2) * q11EdgeS005G036082P04LogH3) = N3.frac (2422578356320438432242746454738002580512339732657413837340974796689526741) (1621972862257357975359811362624527420046127316550169558881032530486083984375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1621972862257357975359811362624527420046127316550169558881032530486083984375 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1621972862257357975359811362624527420046127316550169558881032530486083984375 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1621972862257357975359811362624527420046127316550169558881032530486083984375 + (2422578356320438432242746454738002580512339732657413837340974796689526741 : Int) * 5) * (1621972862257357975359811362624527420046127316550169558881032530486083984375 : Int) = (326817150807792033504205018979643486589737803042691325613547480893906323616 : Int) * 5 * 1621972862257357975359811362624527420046127316550169558881032530486083984375 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G036082P04LogY ^ 2) * q11EdgeS005G036082P04LogH3)) = N3.frac (326817150807792033504205018979643486589737803042691325613547480893906323616) (1621972862257357975359811362624527420046127316550169558881032530486083984375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1621972862257357975359811362624527420046127316550169558881032530486083984375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1621972862257357975359811362624527420046127316550169558881032530486083984375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (326817150807792033504205018979643486589737803042691325613547480893906323616 : Int) * 1621972862257357975359811362624527420046127316550169558881032530486083984375 = (326817150807792033504205018979643486589737803042691325613547480893906323616 : Int) * 1621972862257357975359811362624527420046127316550169558881032530486083984375 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G036082P04LogY ^ 2) * q11EdgeS005G036082P04LogH3)) = q11EdgeS005G036082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G036082P04LogY ^ 2) 2 3 q11EdgeS005G036082P04LogH3 q11EdgeS005G036082P04LogH2 q11EdgeS005G036082P04LogH3_exact hBridge32
theorem q11EdgeS005G036082P04LogH1_exact : hsum (q11EdgeS005G036082P04LogY ^ 2) 1 5 = q11EdgeS005G036082P04LogH1 := by
  have hBridge1 : q11EdgeS005G036082P04LogY = N3.frac (-203244698477) (1995778557075) := by simp only [q11EdgeS005G036082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1995778557075 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1995778557075 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3983132048880369032555625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-203244698477 : Int) * (-203244698477 : Int) * (3983132048880369032555625 : Int) = (41308407459006646119529 : Int) * 1995778557075 * 1995778557075 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082P04LogY * q11EdgeS005G036082P04LogY) = N3.frac (41308407459006646119529) (3983132048880369032555625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P04LogY ^ 2) = (q11EdgeS005G036082P04LogY * q11EdgeS005G036082P04LogY) := pow_two q11EdgeS005G036082P04LogY
  have hBridge8 : (q11EdgeS005G036082P04LogY ^ 2) = N3.frac (41308407459006646119529) (3983132048880369032555625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082P04LogH1 = N3.frac (2167010992720662181391656681965658539061930793773939571155174232682917615515730078845689243830949989) (6460532090071506855041047216941046063716138725440940718596223535755807709361411696546252288818359375) := by simp only [q11EdgeS005G036082P04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G036082P04LogH2 = N3.frac (326817150807792033504205018979643486589737803042691325613547480893906323616) (1621972862257357975359811362624527420046127316550169558881032530486083984375) := by simp only [q11EdgeS005G036082P04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3983132048880369032555625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1621972862257357975359811362624527420046127316550169558881032530486083984375 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (6460532090071506855041047216941046063716138725440940718596223535755807709361411696546252288818359375 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (41308407459006646119529 : Int) * (326817150807792033504205018979643486589737803042691325613547480893906323616 : Int) * (6460532090071506855041047216941046063716138725440940718596223535755807709361411696546252288818359375 : Int) = (13500296030159896377974276318643184489884551960292664956433054097648379061926179996938480891496864 : Int) * 3983132048880369032555625 * 1621972862257357975359811362624527420046127316550169558881032530486083984375 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G036082P04LogY ^ 2) * q11EdgeS005G036082P04LogH2) = N3.frac (13500296030159896377974276318643184489884551960292664956433054097648379061926179996938480891496864) (6460532090071506855041047216941046063716138725440940718596223535755807709361411696546252288818359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (6460532090071506855041047216941046063716138725440940718596223535755807709361411696546252288818359375 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (6460532090071506855041047216941046063716138725440940718596223535755807709361411696546252288818359375 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 6460532090071506855041047216941046063716138725440940718596223535755807709361411696546252288818359375 + (13500296030159896377974276318643184489884551960292664956433054097648379061926179996938480891496864 : Int) * 3) * (6460532090071506855041047216941046063716138725440940718596223535755807709361411696546252288818359375 : Int) = (2167010992720662181391656681965658539061930793773939571155174232682917615515730078845689243830949989 : Int) * 3 * 6460532090071506855041047216941046063716138725440940718596223535755807709361411696546252288818359375 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G036082P04LogY ^ 2) * q11EdgeS005G036082P04LogH2)) = N3.frac (2167010992720662181391656681965658539061930793773939571155174232682917615515730078845689243830949989) (6460532090071506855041047216941046063716138725440940718596223535755807709361411696546252288818359375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6460532090071506855041047216941046063716138725440940718596223535755807709361411696546252288818359375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6460532090071506855041047216941046063716138725440940718596223535755807709361411696546252288818359375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2167010992720662181391656681965658539061930793773939571155174232682917615515730078845689243830949989 : Int) * 6460532090071506855041047216941046063716138725440940718596223535755807709361411696546252288818359375 = (2167010992720662181391656681965658539061930793773939571155174232682917615515730078845689243830949989 : Int) * 6460532090071506855041047216941046063716138725440940718596223535755807709361411696546252288818359375 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G036082P04LogY ^ 2) * q11EdgeS005G036082P04LogH2)) = q11EdgeS005G036082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G036082P04LogY ^ 2) 1 4 q11EdgeS005G036082P04LogH2 q11EdgeS005G036082P04LogH1 q11EdgeS005G036082P04LogH2_exact hBridge32
theorem q11EdgeS005G036082P04LogH0_exact : hsum (q11EdgeS005G036082P04LogY ^ 2) 0 6 = q11EdgeS005G036082P04LogH0 := by
  have hBridge1 : q11EdgeS005G036082P04LogY = N3.frac (-203244698477) (1995778557075) := by simp only [q11EdgeS005G036082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1995778557075 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1995778557075 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3983132048880369032555625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-203244698477 : Int) * (-203244698477 : Int) * (3983132048880369032555625 : Int) = (41308407459006646119529 : Int) * 1995778557075 * 1995778557075 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082P04LogY * q11EdgeS005G036082P04LogY) = N3.frac (41308407459006646119529) (3983132048880369032555625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P04LogY ^ 2) = (q11EdgeS005G036082P04LogY * q11EdgeS005G036082P04LogY) := pow_two q11EdgeS005G036082P04LogY
  have hBridge8 : (q11EdgeS005G036082P04LogY ^ 2) = N3.frac (41308407459006646119529) (3983132048880369032555625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082P04LogH0 = N3.frac (25822668193839345550467804568930364116815571296381537000403712477935094744981102776608041522718541715277789352842072442969556) (25733152420783893951896507968578921158008866716211739999155201869963895989081893066558392417841595521972064894771575927734375) := by simp only [q11EdgeS005G036082P04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G036082P04LogH1 = N3.frac (2167010992720662181391656681965658539061930793773939571155174232682917615515730078845689243830949989) (6460532090071506855041047216941046063716138725440940718596223535755807709361411696546252288818359375) := by simp only [q11EdgeS005G036082P04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3983132048880369032555625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (6460532090071506855041047216941046063716138725440940718596223535755807709361411696546252288818359375 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (25733152420783893951896507968578921158008866716211739999155201869963895989081893066558392417841595521972064894771575927734375 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (41308407459006646119529 : Int) * (2167010992720662181391656681965658539061930793773939571155174232682917615515730078845689243830949989 : Int) * (25733152420783893951896507968578921158008866716211739999155201869963895989081893066558392417841595521972064894771575927734375 : Int) = (89515773055451598571296600351442958806704580169797001248510607971198755899209710049649104876946193305724458070496515235181 : Int) * 3983132048880369032555625 * 6460532090071506855041047216941046063716138725440940718596223535755807709361411696546252288818359375 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G036082P04LogY ^ 2) * q11EdgeS005G036082P04LogH1) = N3.frac (89515773055451598571296600351442958806704580169797001248510607971198755899209710049649104876946193305724458070496515235181) (25733152420783893951896507968578921158008866716211739999155201869963895989081893066558392417841595521972064894771575927734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (25733152420783893951896507968578921158008866716211739999155201869963895989081893066558392417841595521972064894771575927734375 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (25733152420783893951896507968578921158008866716211739999155201869963895989081893066558392417841595521972064894771575927734375 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 25733152420783893951896507968578921158008866716211739999155201869963895989081893066558392417841595521972064894771575927734375 + (89515773055451598571296600351442958806704580169797001248510607971198755899209710049649104876946193305724458070496515235181 : Int) * 1) * (25733152420783893951896507968578921158008866716211739999155201869963895989081893066558392417841595521972064894771575927734375 : Int) = (25822668193839345550467804568930364116815571296381537000403712477935094744981102776608041522718541715277789352842072442969556 : Int) * 1 * 25733152420783893951896507968578921158008866716211739999155201869963895989081893066558392417841595521972064894771575927734375 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G036082P04LogY ^ 2) * q11EdgeS005G036082P04LogH1)) = N3.frac (25822668193839345550467804568930364116815571296381537000403712477935094744981102776608041522718541715277789352842072442969556) (25733152420783893951896507968578921158008866716211739999155201869963895989081893066558392417841595521972064894771575927734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (25733152420783893951896507968578921158008866716211739999155201869963895989081893066558392417841595521972064894771575927734375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (25733152420783893951896507968578921158008866716211739999155201869963895989081893066558392417841595521972064894771575927734375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (25822668193839345550467804568930364116815571296381537000403712477935094744981102776608041522718541715277789352842072442969556 : Int) * 25733152420783893951896507968578921158008866716211739999155201869963895989081893066558392417841595521972064894771575927734375 = (25822668193839345550467804568930364116815571296381537000403712477935094744981102776608041522718541715277789352842072442969556 : Int) * 25733152420783893951896507968578921158008866716211739999155201869963895989081893066558392417841595521972064894771575927734375 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G036082P04LogY ^ 2) * q11EdgeS005G036082P04LogH1)) = q11EdgeS005G036082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G036082P04LogY ^ 2) 0 5 q11EdgeS005G036082P04LogH1 q11EdgeS005G036082P04LogH0 q11EdgeS005G036082P04LogH1_exact hBridge32
theorem q11EdgeS005G036082P04LogP0_exact : (q11EdgeS005G036082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G036082P04LogP0 := by
  have hBridge1 : q11EdgeS005G036082P04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G036082P04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G036082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G036082P04LogP1_exact : (q11EdgeS005G036082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G036082P04LogP1 := by
  have hBridge1 : q11EdgeS005G036082P04LogP1 = N3.frac (41308407459006646119529) (3983132048880369032555625) := by simp only [q11EdgeS005G036082P04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082P04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G036082P04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082P04LogY = N3.frac (-203244698477) (1995778557075) := by simp only [q11EdgeS005G036082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1995778557075 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1995778557075 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3983132048880369032555625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-203244698477 : Int) * (-203244698477 : Int) * (3983132048880369032555625 : Int) = (41308407459006646119529 : Int) * 1995778557075 * 1995778557075 := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082P04LogY * q11EdgeS005G036082P04LogY) = N3.frac (41308407459006646119529) (3983132048880369032555625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P04LogY ^ 2) = (q11EdgeS005G036082P04LogY * q11EdgeS005G036082P04LogY) := pow_two q11EdgeS005G036082P04LogY
  have hBridge10 : (q11EdgeS005G036082P04LogY ^ 2) = N3.frac (41308407459006646119529) (3983132048880369032555625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3983132048880369032555625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3983132048880369032555625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (41308407459006646119529 : Int) * (3983132048880369032555625 : Int) = (41308407459006646119529 : Int) * 1 * 3983132048880369032555625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082P04LogP0 * (q11EdgeS005G036082P04LogY ^ 2)) = N3.frac (41308407459006646119529) (3983132048880369032555625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3983132048880369032555625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3983132048880369032555625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (41308407459006646119529 : Int) * 3983132048880369032555625 = (41308407459006646119529 : Int) * 3983132048880369032555625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G036082P04LogP0 * (q11EdgeS005G036082P04LogY ^ 2)) = q11EdgeS005G036082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P04LogY ^ 2) 0 q11EdgeS005G036082P04LogP0 q11EdgeS005G036082P04LogP1 q11EdgeS005G036082P04LogP0_exact hBridge19
theorem q11EdgeS005G036082P04LogP2_exact : (q11EdgeS005G036082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G036082P04LogP2 := by
  have hBridge1 : q11EdgeS005G036082P04LogP2 = N3.frac (1706384526799315917908050342504526793755181841) (15865340918817926520053180193822927111118719140625) := by simp only [q11EdgeS005G036082P04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082P04LogP1 = N3.frac (41308407459006646119529) (3983132048880369032555625) := by simp only [q11EdgeS005G036082P04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082P04LogY = N3.frac (-203244698477) (1995778557075) := by simp only [q11EdgeS005G036082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1995778557075 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1995778557075 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3983132048880369032555625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-203244698477 : Int) * (-203244698477 : Int) * (3983132048880369032555625 : Int) = (41308407459006646119529 : Int) * 1995778557075 * 1995778557075 := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082P04LogY * q11EdgeS005G036082P04LogY) = N3.frac (41308407459006646119529) (3983132048880369032555625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P04LogY ^ 2) = (q11EdgeS005G036082P04LogY * q11EdgeS005G036082P04LogY) := pow_two q11EdgeS005G036082P04LogY
  have hBridge10 : (q11EdgeS005G036082P04LogY ^ 2) = N3.frac (41308407459006646119529) (3983132048880369032555625) := hBridge9.trans hBridge8
  have hInt11 : (3983132048880369032555625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3983132048880369032555625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (15865340918817926520053180193822927111118719140625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (41308407459006646119529 : Int) * (41308407459006646119529 : Int) * (15865340918817926520053180193822927111118719140625 : Int) = (1706384526799315917908050342504526793755181841 : Int) * 3983132048880369032555625 * 3983132048880369032555625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082P04LogP1 * (q11EdgeS005G036082P04LogY ^ 2)) = N3.frac (1706384526799315917908050342504526793755181841) (15865340918817926520053180193822927111118719140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15865340918817926520053180193822927111118719140625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (15865340918817926520053180193822927111118719140625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1706384526799315917908050342504526793755181841 : Int) * 15865340918817926520053180193822927111118719140625 = (1706384526799315917908050342504526793755181841 : Int) * 15865340918817926520053180193822927111118719140625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G036082P04LogP1 * (q11EdgeS005G036082P04LogY ^ 2)) = q11EdgeS005G036082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P04LogY ^ 2) 1 q11EdgeS005G036082P04LogP1 q11EdgeS005G036082P04LogP2 q11EdgeS005G036082P04LogP1_exact hBridge19
theorem q11EdgeS005G036082P04LogP3_exact : (q11EdgeS005G036082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G036082P04LogP3 := by
  have hBridge1 : q11EdgeS005G036082P04LogP3 = N3.frac (70488027314770387894937882801847348602629542654960632088278416272889) (63193747880156804234797845297059509871927038307149463333027241447509765625) := by simp only [q11EdgeS005G036082P04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082P04LogP2 = N3.frac (1706384526799315917908050342504526793755181841) (15865340918817926520053180193822927111118719140625) := by simp only [q11EdgeS005G036082P04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082P04LogY = N3.frac (-203244698477) (1995778557075) := by simp only [q11EdgeS005G036082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1995778557075 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1995778557075 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3983132048880369032555625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-203244698477 : Int) * (-203244698477 : Int) * (3983132048880369032555625 : Int) = (41308407459006646119529 : Int) * 1995778557075 * 1995778557075 := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082P04LogY * q11EdgeS005G036082P04LogY) = N3.frac (41308407459006646119529) (3983132048880369032555625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P04LogY ^ 2) = (q11EdgeS005G036082P04LogY * q11EdgeS005G036082P04LogY) := pow_two q11EdgeS005G036082P04LogY
  have hBridge10 : (q11EdgeS005G036082P04LogY ^ 2) = N3.frac (41308407459006646119529) (3983132048880369032555625) := hBridge9.trans hBridge8
  have hInt11 : (15865340918817926520053180193822927111118719140625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3983132048880369032555625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (63193747880156804234797845297059509871927038307149463333027241447509765625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1706384526799315917908050342504526793755181841 : Int) * (41308407459006646119529 : Int) * (63193747880156804234797845297059509871927038307149463333027241447509765625 : Int) = (70488027314770387894937882801847348602629542654960632088278416272889 : Int) * 15865340918817926520053180193822927111118719140625 * 3983132048880369032555625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082P04LogP2 * (q11EdgeS005G036082P04LogY ^ 2)) = N3.frac (70488027314770387894937882801847348602629542654960632088278416272889) (63193747880156804234797845297059509871927038307149463333027241447509765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (63193747880156804234797845297059509871927038307149463333027241447509765625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (63193747880156804234797845297059509871927038307149463333027241447509765625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (70488027314770387894937882801847348602629542654960632088278416272889 : Int) * 63193747880156804234797845297059509871927038307149463333027241447509765625 = (70488027314770387894937882801847348602629542654960632088278416272889 : Int) * 63193747880156804234797845297059509871927038307149463333027241447509765625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G036082P04LogP2 * (q11EdgeS005G036082P04LogY ^ 2)) = q11EdgeS005G036082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P04LogY ^ 2) 2 q11EdgeS005G036082P04LogP2 q11EdgeS005G036082P04LogP3 q11EdgeS005G036082P04LogP2_exact hBridge19
theorem q11EdgeS005G036082P04LogP4_exact : (q11EdgeS005G036082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G036082P04LogP4 := by
  have hBridge1 : q11EdgeS005G036082P04LogP4 = N3.frac (2911748153300125304046472727178638285859366697722759244970986349601363038313431438976149281) (251709042470318448897703138322378418066862547744452235789463254639836664001093962203100738525390625) := by simp only [q11EdgeS005G036082P04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082P04LogP3 = N3.frac (70488027314770387894937882801847348602629542654960632088278416272889) (63193747880156804234797845297059509871927038307149463333027241447509765625) := by simp only [q11EdgeS005G036082P04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082P04LogY = N3.frac (-203244698477) (1995778557075) := by simp only [q11EdgeS005G036082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1995778557075 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1995778557075 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3983132048880369032555625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-203244698477 : Int) * (-203244698477 : Int) * (3983132048880369032555625 : Int) = (41308407459006646119529 : Int) * 1995778557075 * 1995778557075 := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082P04LogY * q11EdgeS005G036082P04LogY) = N3.frac (41308407459006646119529) (3983132048880369032555625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P04LogY ^ 2) = (q11EdgeS005G036082P04LogY * q11EdgeS005G036082P04LogY) := pow_two q11EdgeS005G036082P04LogY
  have hBridge10 : (q11EdgeS005G036082P04LogY ^ 2) = N3.frac (41308407459006646119529) (3983132048880369032555625) := hBridge9.trans hBridge8
  have hInt11 : (63193747880156804234797845297059509871927038307149463333027241447509765625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3983132048880369032555625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (251709042470318448897703138322378418066862547744452235789463254639836664001093962203100738525390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (70488027314770387894937882801847348602629542654960632088278416272889 : Int) * (41308407459006646119529 : Int) * (251709042470318448897703138322378418066862547744452235789463254639836664001093962203100738525390625 : Int) = (2911748153300125304046472727178638285859366697722759244970986349601363038313431438976149281 : Int) * 63193747880156804234797845297059509871927038307149463333027241447509765625 * 3983132048880369032555625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082P04LogP3 * (q11EdgeS005G036082P04LogY ^ 2)) = N3.frac (2911748153300125304046472727178638285859366697722759244970986349601363038313431438976149281) (251709042470318448897703138322378418066862547744452235789463254639836664001093962203100738525390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (251709042470318448897703138322378418066862547744452235789463254639836664001093962203100738525390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (251709042470318448897703138322378418066862547744452235789463254639836664001093962203100738525390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2911748153300125304046472727178638285859366697722759244970986349601363038313431438976149281 : Int) * 251709042470318448897703138322378418066862547744452235789463254639836664001093962203100738525390625 = (2911748153300125304046472727178638285859366697722759244970986349601363038313431438976149281 : Int) * 251709042470318448897703138322378418066862547744452235789463254639836664001093962203100738525390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G036082P04LogP3 * (q11EdgeS005G036082P04LogY ^ 2)) = q11EdgeS005G036082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P04LogY ^ 2) 3 q11EdgeS005G036082P04LogP3 q11EdgeS005G036082P04LogP4 q11EdgeS005G036082P04LogP3_exact hBridge19
theorem q11EdgeS005G036082P04LogP5_exact : (q11EdgeS005G036082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G036082P04LogP5 := by
  have hBridge1 : q11EdgeS005G036082P04LogP5 = N3.frac (120279679134531723401573134534607504118171705358210303330578008232505893575849932073941421954267468936501673408649) (1002590354056515348775188622152425499662683118813444415551501371557034908665528301294482821474347877479431099796295166015625) := by simp only [q11EdgeS005G036082P04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082P04LogP4 = N3.frac (2911748153300125304046472727178638285859366697722759244970986349601363038313431438976149281) (251709042470318448897703138322378418066862547744452235789463254639836664001093962203100738525390625) := by simp only [q11EdgeS005G036082P04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082P04LogY = N3.frac (-203244698477) (1995778557075) := by simp only [q11EdgeS005G036082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1995778557075 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1995778557075 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3983132048880369032555625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-203244698477 : Int) * (-203244698477 : Int) * (3983132048880369032555625 : Int) = (41308407459006646119529 : Int) * 1995778557075 * 1995778557075 := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082P04LogY * q11EdgeS005G036082P04LogY) = N3.frac (41308407459006646119529) (3983132048880369032555625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P04LogY ^ 2) = (q11EdgeS005G036082P04LogY * q11EdgeS005G036082P04LogY) := pow_two q11EdgeS005G036082P04LogY
  have hBridge10 : (q11EdgeS005G036082P04LogY ^ 2) = N3.frac (41308407459006646119529) (3983132048880369032555625) := hBridge9.trans hBridge8
  have hInt11 : (251709042470318448897703138322378418066862547744452235789463254639836664001093962203100738525390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3983132048880369032555625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1002590354056515348775188622152425499662683118813444415551501371557034908665528301294482821474347877479431099796295166015625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2911748153300125304046472727178638285859366697722759244970986349601363038313431438976149281 : Int) * (41308407459006646119529 : Int) * (1002590354056515348775188622152425499662683118813444415551501371557034908665528301294482821474347877479431099796295166015625 : Int) = (120279679134531723401573134534607504118171705358210303330578008232505893575849932073941421954267468936501673408649 : Int) * 251709042470318448897703138322378418066862547744452235789463254639836664001093962203100738525390625 * 3983132048880369032555625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082P04LogP4 * (q11EdgeS005G036082P04LogY ^ 2)) = N3.frac (120279679134531723401573134534607504118171705358210303330578008232505893575849932073941421954267468936501673408649) (1002590354056515348775188622152425499662683118813444415551501371557034908665528301294482821474347877479431099796295166015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1002590354056515348775188622152425499662683118813444415551501371557034908665528301294482821474347877479431099796295166015625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1002590354056515348775188622152425499662683118813444415551501371557034908665528301294482821474347877479431099796295166015625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (120279679134531723401573134534607504118171705358210303330578008232505893575849932073941421954267468936501673408649 : Int) * 1002590354056515348775188622152425499662683118813444415551501371557034908665528301294482821474347877479431099796295166015625 = (120279679134531723401573134534607504118171705358210303330578008232505893575849932073941421954267468936501673408649 : Int) * 1002590354056515348775188622152425499662683118813444415551501371557034908665528301294482821474347877479431099796295166015625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G036082P04LogP4 * (q11EdgeS005G036082P04LogY ^ 2)) = q11EdgeS005G036082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P04LogY ^ 2) 4 q11EdgeS005G036082P04LogP4 q11EdgeS005G036082P04LogP5 q11EdgeS005G036082P04LogP4_exact hBridge19
theorem q11EdgeS005G036082P04LogP6_exact : (q11EdgeS005G036082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G036082P04LogP6 := by
  have hBridge1 : q11EdgeS005G036082P04LogP6 = N3.frac (4968561994727816300558106388048560338271209490321314489886257573490464228693471496539747226061058616254088809570006591345473402116406321) (3993449771140822588960687304507295282203805091988016266932426064160382466575560794640511495306449991577846945816015444087185083565771579742431640625) := by simp only [q11EdgeS005G036082P04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082P04LogP5 = N3.frac (120279679134531723401573134534607504118171705358210303330578008232505893575849932073941421954267468936501673408649) (1002590354056515348775188622152425499662683118813444415551501371557034908665528301294482821474347877479431099796295166015625) := by simp only [q11EdgeS005G036082P04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082P04LogY = N3.frac (-203244698477) (1995778557075) := by simp only [q11EdgeS005G036082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1995778557075 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1995778557075 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3983132048880369032555625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-203244698477 : Int) * (-203244698477 : Int) * (3983132048880369032555625 : Int) = (41308407459006646119529 : Int) * 1995778557075 * 1995778557075 := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082P04LogY * q11EdgeS005G036082P04LogY) = N3.frac (41308407459006646119529) (3983132048880369032555625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P04LogY ^ 2) = (q11EdgeS005G036082P04LogY * q11EdgeS005G036082P04LogY) := pow_two q11EdgeS005G036082P04LogY
  have hBridge10 : (q11EdgeS005G036082P04LogY ^ 2) = N3.frac (41308407459006646119529) (3983132048880369032555625) := hBridge9.trans hBridge8
  have hInt11 : (1002590354056515348775188622152425499662683118813444415551501371557034908665528301294482821474347877479431099796295166015625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3983132048880369032555625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3993449771140822588960687304507295282203805091988016266932426064160382466575560794640511495306449991577846945816015444087185083565771579742431640625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (120279679134531723401573134534607504118171705358210303330578008232505893575849932073941421954267468936501673408649 : Int) * (41308407459006646119529 : Int) * (3993449771140822588960687304507295282203805091988016266932426064160382466575560794640511495306449991577846945816015444087185083565771579742431640625 : Int) = (4968561994727816300558106388048560338271209490321314489886257573490464228693471496539747226061058616254088809570006591345473402116406321 : Int) * 1002590354056515348775188622152425499662683118813444415551501371557034908665528301294482821474347877479431099796295166015625 * 3983132048880369032555625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082P04LogP5 * (q11EdgeS005G036082P04LogY ^ 2)) = N3.frac (4968561994727816300558106388048560338271209490321314489886257573490464228693471496539747226061058616254088809570006591345473402116406321) (3993449771140822588960687304507295282203805091988016266932426064160382466575560794640511495306449991577846945816015444087185083565771579742431640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3993449771140822588960687304507295282203805091988016266932426064160382466575560794640511495306449991577846945816015444087185083565771579742431640625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3993449771140822588960687304507295282203805091988016266932426064160382466575560794640511495306449991577846945816015444087185083565771579742431640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4968561994727816300558106388048560338271209490321314489886257573490464228693471496539747226061058616254088809570006591345473402116406321 : Int) * 3993449771140822588960687304507295282203805091988016266932426064160382466575560794640511495306449991577846945816015444087185083565771579742431640625 = (4968561994727816300558106388048560338271209490321314489886257573490464228693471496539747226061058616254088809570006591345473402116406321 : Int) * 3993449771140822588960687304507295282203805091988016266932426064160382466575560794640511495306449991577846945816015444087185083565771579742431640625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G036082P04LogP5 * (q11EdgeS005G036082P04LogY ^ 2)) = q11EdgeS005G036082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P04LogY ^ 2) 5 q11EdgeS005G036082P04LogP5 q11EdgeS005G036082P04LogP6 q11EdgeS005G036082P04LogP5_exact hBridge19
def q11EdgeS005G036082P04LogPositive : QI := ⟨((-224721600117 : Rat) / 1099511627776), ((-112360800057 : Rat) / 549755813888)⟩
theorem q11EdgeS005G036082P04LogPositive_exact : logPos q11EdgeS005G036082P04LogArgument q11EdgeS005G036082P04LogK = q11EdgeS005G036082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G036082P04LogArgument q11EdgeS005G036082P04LogK q11EdgeS005G036082P04LogDown q11EdgeS005G036082P04LogUp q11EdgeS005G036082P04LogY q11EdgeS005G036082P04LogH0 q11EdgeS005G036082P04LogP6 q11EdgeS005G036082P04LogPositive
    q11EdgeS005G036082P04LogDown_exact q11EdgeS005G036082P04LogUp_exact q11EdgeS005G036082P04LogY_exact q11EdgeS005G036082P04LogH0_exact q11EdgeS005G036082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082P04LogDown = N3.frac (896266929299) (1099511627776) := by simp only [q11EdgeS005G036082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G036082P04LogUp = N3.frac (224066732325) (274877906944) := by simp only [q11EdgeS005G036082P04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G036082P04LogY = N3.frac (-203244698477) (1995778557075) := by simp only [q11EdgeS005G036082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G036082P04LogH0 = N3.frac (25822668193839345550467804568930364116815571296381537000403712477935094744981102776608041522718541715277789352842072442969556) (25733152420783893951896507968578921158008866716211739999155201869963895989081893066558392417841595521972064894771575927734375) := by simp only [q11EdgeS005G036082P04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G036082P04LogP6 = N3.frac (4968561994727816300558106388048560338271209490321314489886257573490464228693471496539747226061058616254088809570006591345473402116406321) (3993449771140822588960687304507295282203805091988016266932426064160382466575560794640511495306449991577846945816015444087185083565771579742431640625) := by simp only [q11EdgeS005G036082P04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (896266929299 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G036082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1995778557075 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-203244698477 : Int) * 1 < (0 : Int) * 1995778557075 := by decide +kernel
  have hBridge16 : q11EdgeS005G036082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G036082P04LogY) = N3.frac (203244698477) (1995778557075) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-203244698477) (1995778557075))
  have hInt18 : (1995778557075 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (25733152420783893951896507968578921158008866716211739999155201869963895989081893066558392417841595521972064894771575927734375 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (51357673807343123111715832133261678706991124094937059965689030507016886119435240498385355355911519996757189134145477516777515411376953125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-203244698477 : Int) * (25822668193839345550467804568930364116815571296381537000403712477935094744981102776608041522718541715277789352842072442969556 : Int) * (51357673807343123111715832133261678706991124094937059965689030507016886119435240498385355355911519996757189134145477516777515411376953125 : Int) = (-5248320410928495975383840525908414817332001193551561488796871569849320847020111442894648888098425956258780681313507976671138187710566212 : Int) * 1995778557075 * 25733152420783893951896507968578921158008866716211739999155201869963895989081893066558392417841595521972064894771575927734375 := by decide +kernel
  have hBridge22 : (q11EdgeS005G036082P04LogY * q11EdgeS005G036082P04LogH0) = N3.frac (-5248320410928495975383840525908414817332001193551561488796871569849320847020111442894648888098425956258780681313507976671138187710566212) (51357673807343123111715832133261678706991124094937059965689030507016886119435240498385355355911519996757189134145477516777515411376953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (51357673807343123111715832133261678706991124094937059965689030507016886119435240498385355355911519996757189134145477516777515411376953125 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (51357673807343123111715832133261678706991124094937059965689030507016886119435240498385355355911519996757189134145477516777515411376953125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-5248320410928495975383840525908414817332001193551561488796871569849320847020111442894648888098425956258780681313507976671138187710566212 : Int) * (51357673807343123111715832133261678706991124094937059965689030507016886119435240498385355355911519996757189134145477516777515411376953125 : Int) = (-10496640821856991950767681051816829634664002387103122977593743139698641694040222885789297776196851912517561362627015953342276375421132424 : Int) * 1 * 51357673807343123111715832133261678706991124094937059965689030507016886119435240498385355355911519996757189134145477516777515411376953125 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G036082P04LogY * q11EdgeS005G036082P04LogH0)) = N3.frac (-10496640821856991950767681051816829634664002387103122977593743139698641694040222885789297776196851912517561362627015953342276375421132424) (51357673807343123111715832133261678706991124094937059965689030507016886119435240498385355355911519996757189134145477516777515411376953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1995778557075 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3993449771140822588960687304507295282203805091988016266932426064160382466575560794640511495306449991577846945816015444087185083565771579742431640625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (7970041421998919883224526332489840922127665052562380748410025326859129490522302139186580425442657399131881280055883011426237586577358899277393519878387451171875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (203244698477 : Int) * (4968561994727816300558106388048560338271209490321314489886257573490464228693471496539747226061058616254088809570006591345473402116406321 : Int) * (7970041421998919883224526332489840922127665052562380748410025326859129490522302139186580425442657399131881280055883011426237586577358899277393519878387451171875 : Int) = (1009833884482736687691577939657017202385873096310456413343223486550027070595558985972614873806577014851985131319435861680913299351972376366461873117 : Int) * 1995778557075 * 3993449771140822588960687304507295282203805091988016266932426064160382466575560794640511495306449991577846945816015444087185083565771579742431640625 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G036082P04LogY) * q11EdgeS005G036082P04LogP6) = N3.frac (1009833884482736687691577939657017202385873096310456413343223486550027070595558985972614873806577014851985131319435861680913299351972376366461873117) (7970041421998919883224526332489840922127665052562380748410025326859129490522302139186580425442657399131881280055883011426237586577358899277393519878387451171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1995778557075 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1995778557075 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3983132048880369032555625 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-203244698477 : Int) * (-203244698477 : Int) * (3983132048880369032555625 : Int) = (41308407459006646119529 : Int) * 1995778557075 * 1995778557075 := by decide +kernel
  have hBridge37 : (q11EdgeS005G036082P04LogY * q11EdgeS005G036082P04LogY) = N3.frac (41308407459006646119529) (3983132048880369032555625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G036082P04LogY ^ 2) = (q11EdgeS005G036082P04LogY * q11EdgeS005G036082P04LogY) := pow_two q11EdgeS005G036082P04LogY
  have hBridge39 : (q11EdgeS005G036082P04LogY ^ 2) = N3.frac (41308407459006646119529) (3983132048880369032555625) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3983132048880369032555625 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3983132048880369032555625 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3983132048880369032555625 - (41308407459006646119529 : Int) * 1) * (3983132048880369032555625 : Int) = (3941823641421362386436096 : Int) * 1 * 3983132048880369032555625 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G036082P04LogY ^ 2)) = N3.frac (3941823641421362386436096) (3983132048880369032555625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (7970041421998919883224526332489840922127665052562380748410025326859129490522302139186580425442657399131881280055883011426237586577358899277393519878387451171875 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3983132048880369032555625 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (7887385433072407561472868700075705783041715455853936026493108077942968502196953073660502569408157600574169428533566570503515065559631790080000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3941823641421362386436096 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1009833884482736687691577939657017202385873096310456413343223486550027070595558985972614873806577014851985131319435861680913299351972376366461873117 : Int) * 3983132048880369032555625 * (7887385433072407561472868700075705783041715455853936026493108077942968502196953073660502569408157600574169428533566570503515065559631790080000000000000000000000 : Int) = (1009833884482736687691577939657017202385873096310456413343223486550027070595558985972614873806577014851985131319435861680913299351972376366461873117 : Int) * 7970041421998919883224526332489840922127665052562380748410025326859129490522302139186580425442657399131881280055883011426237586577358899277393519878387451171875 * (3941823641421362386436096 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G036082P04LogY) * q11EdgeS005G036082P04LogP6) / ((1 : Rat) - (q11EdgeS005G036082P04LogY ^ 2))) = N3.frac (1009833884482736687691577939657017202385873096310456413343223486550027070595558985972614873806577014851985131319435861680913299351972376366461873117) (7887385433072407561472868700075705783041715455853936026493108077942968502196953073660502569408157600574169428533566570503515065559631790080000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (7887385433072407561472868700075705783041715455853936026493108077942968502196953073660502569408157600574169428533566570503515065559631790080000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (3943692716536203780736434350037852891520857727926968013246554038971484251098476536830251284704078800287084714266783285251757532779815895040000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (1009833884482736687691577939657017202385873096310456413343223486550027070595558985972614873806577014851985131319435861680913299351972376366461873117 : Int) * (3943692716536203780736434350037852891520857727926968013246554038971484251098476536830251284704078800287084714266783285251757532779815895040000000000000000000000 : Int) = (1009833884482736687691577939657017202385873096310456413343223486550027070595558985972614873806577014851985131319435861680913299351972376366461873117 : Int) * 1 * 7887385433072407561472868700075705783041715455853936026493108077942968502196953073660502569408157600574169428533566570503515065559631790080000000000000000000000 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G036082P04LogY) * q11EdgeS005G036082P04LogP6) / ((1 : Rat) - (q11EdgeS005G036082P04LogY ^ 2)))) = N3.frac (1009833884482736687691577939657017202385873096310456413343223486550027070595558985972614873806577014851985131319435861680913299351972376366461873117) (3943692716536203780736434350037852891520857727926968013246554038971484251098476536830251284704078800287084714266783285251757532779815895040000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge61 : (q11EdgeS005G036082P04LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G036082P04LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge62 : (q11EdgeS005G036082P04LogK : Rat) = N3.frac (0) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G036082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((224066732325 : Int) * 1099511627776 - (896266929299 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G036082P04LogUp - q11EdgeS005G036082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (896266929299 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (896266929299 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (896266929299 : Int) = (1 : Int) * 1099511627776 * (896266929299 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G036082P04LogUp - q11EdgeS005G036082P04LogDown) / q11EdgeS005G036082P04LogDown) = N3.frac (1) (896266929299) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (51357673807343123111715832133261678706991124094937059965689030507016886119435240498385355355911519996757189134145477516777515411376953125 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (3943692716536203780736434350037852891520857727926968013246554038971484251098476536830251284704078800287084714266783285251757532779815895040000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (1239446282339949759660022224297610908763698143062761375591774126533895050345235483003793260906996194375940910198131889650552367445084995584000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-10496640821856991950767681051816829634664002387103122977593743139698641694040222885789297776196851912517561362627015953342276375421132424 : Int) * 3943692716536203780736434350037852891520857727926968013246554038971484251098476536830251284704078800287084714266783285251757532779815895040000000000000000000000 - (1009833884482736687691577939657017202385873096310456413343223486550027070595558985972614873806577014851985131319435861680913299351972376366461873117 : Int) * 51357673807343123111715832133261678706991124094937059965689030507016886119435240498385355355911519996757189134145477516777515411376953125) * (1239446282339949759660022224297610908763698143062761375591774126533895050345235483003793260906996194375940910198131889650552367445084995584000000000000000000000 : Int) = (-253321879268303805051100448410863086354690997081693732453782655562410640307246200566207906675185027832064248719525423517606070198655033061362472472659609422837 : Int) * 51357673807343123111715832133261678706991124094937059965689030507016886119435240498385355355911519996757189134145477516777515411376953125 * 3943692716536203780736434350037852891520857727926968013246554038971484251098476536830251284704078800287084714266783285251757532779815895040000000000000000000000 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G036082P04LogY * q11EdgeS005G036082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G036082P04LogY) * q11EdgeS005G036082P04LogP6) / ((1 : Rat) - (q11EdgeS005G036082P04LogY ^ 2))))) = N3.frac (-253321879268303805051100448410863086354690997081693732453782655562410640307246200566207906675185027832064248719525423517606070198655033061362472472659609422837) (1239446282339949759660022224297610908763698143062761375591774126533895050345235483003793260906996194375940910198131889650552367445084995584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G036082P04LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1239446282339949759660022224297610908763698143062761375591774126533895050345235483003793260906996194375940910198131889650552367445084995584000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (1239446282339949759660022224297610908763698143062761375591774126533895050345235483003793260906996194375940910198131889650552367445084995584000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-253321879268303805051100448410863086354690997081693732453782655562410640307246200566207906675185027832064248719525423517606070198655033061362472472659609422837 : Int) * 1 + (0 : Int) * 1239446282339949759660022224297610908763698143062761375591774126533895050345235483003793260906996194375940910198131889650552367445084995584000000000000000000000) * (1239446282339949759660022224297610908763698143062761375591774126533895050345235483003793260906996194375940910198131889650552367445084995584000000000000000000000 : Int) = (-253321879268303805051100448410863086354690997081693732453782655562410640307246200566207906675185027832064248719525423517606070198655033061362472472659609422837 : Int) * 1239446282339949759660022224297610908763698143062761375591774126533895050345235483003793260906996194375940910198131889650552367445084995584000000000000000000000 * 1 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G036082P04LogY * q11EdgeS005G036082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G036082P04LogY) * q11EdgeS005G036082P04LogP6) / ((1 : Rat) - (q11EdgeS005G036082P04LogY ^ 2))))) + ((q11EdgeS005G036082P04LogK : Rat) * L2.lo)) = N3.frac (-253321879268303805051100448410863086354690997081693732453782655562410640307246200566207906675185027832064248719525423517606070198655033061362472472659609422837) (1239446282339949759660022224297610908763698143062761375591774126533895050345235483003793260906996194375940910198131889650552367445084995584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (51357673807343123111715832133261678706991124094937059965689030507016886119435240498385355355911519996757189134145477516777515411376953125 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (3943692716536203780736434350037852891520857727926968013246554038971484251098476536830251284704078800287084714266783285251757532779815895040000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (43380619881898241588100777850416381806729435007196648145712094428686326762083241905132764131744866803157931856934616137769332860577974845440000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-10496640821856991950767681051816829634664002387103122977593743139698641694040222885789297776196851912517561362627015953342276375421132424 : Int) * 3943692716536203780736434350037852891520857727926968013246554038971484251098476536830251284704078800287084714266783285251757532779815895040000000000000000000000 + (1009833884482736687691577939657017202385873096310456413343223486550027070595558985972614873806577014851985131319435861680913299351972376366461873117 : Int) * 51357673807343123111715832133261678706991124094937059965689030507016886119435240498385355355911519996757189134145477516777515411376953125) * (43380619881898241588100777850416381806729435007196648145712094428686326762083241905132764131744866803157931856934616137769332860577974845440000000000000000000000 : Int) = (-8866265774368416831329895487250993307741730519406791427763562903590821494049516424264174435940078446898504010856646150227184867995946064561943144263024168590721 : Int) * 51357673807343123111715832133261678706991124094937059965689030507016886119435240498385355355911519996757189134145477516777515411376953125 * 3943692716536203780736434350037852891520857727926968013246554038971484251098476536830251284704078800287084714266783285251757532779815895040000000000000000000000 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G036082P04LogY * q11EdgeS005G036082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G036082P04LogY) * q11EdgeS005G036082P04LogP6) / ((1 : Rat) - (q11EdgeS005G036082P04LogY ^ 2))))) = N3.frac (-8866265774368416831329895487250993307741730519406791427763562903590821494049516424264174435940078446898504010856646150227184867995946064561943144263024168590721) (43380619881898241588100777850416381806729435007196648145712094428686326762083241905132764131744866803157931856934616137769332860577974845440000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (43380619881898241588100777850416381806729435007196648145712094428686326762083241905132764131744866803157931856934616137769332860577974845440000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (896266929299 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (43380619881898241588100777850416381806729435007196648145712094428686326762083241905132764131744866803157931856934616137769332860577974845440000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-8866265774368416831329895487250993307741730519406791427763562903590821494049516424264174435940078446898504010856646150227184867995946064561943144263024168590721 : Int) * 896266929299 + (1 : Int) * 43380619881898241588100777850416381806729435007196648145712094428686326762083241905132764131744866803157931856934616137769332860577974845440000000000000000000000) * (43380619881898241588100777850416381806729435007196648145712094428686326762083241905132764131744866803157931856934616137769332860577974845440000000000000000000000 : Int) = (-8866265774320015380307009192924431386982993735200546173645155822250985092356204316509518097742766115840991032134476260570343787418293902001943144263024168590721 : Int) * 43380619881898241588100777850416381806729435007196648145712094428686326762083241905132764131744866803157931856934616137769332860577974845440000000000000000000000 * 896266929299 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G036082P04LogY * q11EdgeS005G036082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G036082P04LogY) * q11EdgeS005G036082P04LogP6) / ((1 : Rat) - (q11EdgeS005G036082P04LogY ^ 2))))) + ((q11EdgeS005G036082P04LogUp - q11EdgeS005G036082P04LogDown) / q11EdgeS005G036082P04LogDown)) = N3.frac (-8866265774320015380307009192924431386982993735200546173645155822250985092356204316509518097742766115840991032134476260570343787418293902001943144263024168590721) (43380619881898241588100777850416381806729435007196648145712094428686326762083241905132764131744866803157931856934616137769332860577974845440000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G036082P04LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (43380619881898241588100777850416381806729435007196648145712094428686326762083241905132764131744866803157931856934616137769332860577974845440000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (43380619881898241588100777850416381806729435007196648145712094428686326762083241905132764131744866803157931856934616137769332860577974845440000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-8866265774320015380307009192924431386982993735200546173645155822250985092356204316509518097742766115840991032134476260570343787418293902001943144263024168590721 : Int) * 1 + (0 : Int) * 43380619881898241588100777850416381806729435007196648145712094428686326762083241905132764131744866803157931856934616137769332860577974845440000000000000000000000) * (43380619881898241588100777850416381806729435007196648145712094428686326762083241905132764131744866803157931856934616137769332860577974845440000000000000000000000 : Int) = (-8866265774320015380307009192924431386982993735200546173645155822250985092356204316509518097742766115840991032134476260570343787418293902001943144263024168590721 : Int) * 43380619881898241588100777850416381806729435007196648145712094428686326762083241905132764131744866803157931856934616137769332860577974845440000000000000000000000 * 1 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G036082P04LogY * q11EdgeS005G036082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G036082P04LogY) * q11EdgeS005G036082P04LogP6) / ((1 : Rat) - (q11EdgeS005G036082P04LogY ^ 2))))) + ((q11EdgeS005G036082P04LogUp - q11EdgeS005G036082P04LogDown) / q11EdgeS005G036082P04LogDown)) + ((q11EdgeS005G036082P04LogK : Rat) * L2.hi)) = N3.frac (-8866265774320015380307009192924431386982993735200546173645155822250985092356204316509518097742766115840991032134476260570343787418293902001943144263024168590721) (43380619881898241588100777850416381806729435007196648145712094428686326762083241905132764131744866803157931856934616137769332860577974845440000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1239446282339949759660022224297610908763698143062761375591774126533895050345235483003793260906996194375940910198131889650552367445084995584000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (-224721600117 : Int) * 1239446282339949759660022224297610908763698143062761375591774126533895050345235483003793260906996194375940910198131889650552367445084995584000000000000000000000 ≤ (-253321879268303805051100448410863086354690997081693732453782655562410640307246200566207906675185027832064248719525423517606070198655033061362472472659609422837 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (-253321879268303805051100448410863086354690997081693732453782655562410640307246200566207906675185027832064248719525423517606070198655033061362472472659609422837 : Int) * 1099511627776 < ((-224721600117 : Int)+1) * 1239446282339949759660022224297610908763698143062761375591774126533895050345235483003793260906996194375940910198131889650552367445084995584000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G036082P04LogY * q11EdgeS005G036082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G036082P04LogY) * q11EdgeS005G036082P04LogP6) / ((1 : Rat) - (q11EdgeS005G036082P04LogY ^ 2))))) + ((q11EdgeS005G036082P04LogK : Rat) * L2.lo))) = N3.frac (-224721600117) 1099511627776 := root129_rdn_cert (-224721600117 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (43380619881898241588100777850416381806729435007196648145712094428686326762083241905132764131744866803157931856934616137769332860577974845440000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((-224721600114 : Int)-1) * 43380619881898241588100777850416381806729435007196648145712094428686326762083241905132764131744866803157931856934616137769332860577974845440000000000000000000000 < (-8866265774320015380307009192924431386982993735200546173645155822250985092356204316509518097742766115840991032134476260570343787418293902001943144263024168590721 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (-8866265774320015380307009192924431386982993735200546173645155822250985092356204316509518097742766115840991032134476260570343787418293902001943144263024168590721 : Int) * 1099511627776 ≤ (-224721600114 : Int) * 43380619881898241588100777850416381806729435007196648145712094428686326762083241905132764131744866803157931856934616137769332860577974845440000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G036082P04LogY * q11EdgeS005G036082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G036082P04LogY) * q11EdgeS005G036082P04LogP6) / ((1 : Rat) - (q11EdgeS005G036082P04LogY ^ 2))))) + ((q11EdgeS005G036082P04LogUp - q11EdgeS005G036082P04LogDown) / q11EdgeS005G036082P04LogDown)) + ((q11EdgeS005G036082P04LogK : Rat) * L2.hi))) = N3.frac (-224721600114) 1099511627776 := root129_rup_cert (-224721600114 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G036082P04LogPositive.lo = N3.frac (-224721600117) (1099511627776) := by simp only [q11EdgeS005G036082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G036082P04LogPositive.hi = N3.frac (-112360800057) (549755813888) := by simp only [q11EdgeS005G036082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (-224721600117 : Int) * 1099511627776 = (-224721600117 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G036082P04LogY * q11EdgeS005G036082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G036082P04LogY) * q11EdgeS005G036082P04LogP6) / ((1 : Rat) - (q11EdgeS005G036082P04LogY ^ 2))))) + ((q11EdgeS005G036082P04LogK : Rat) * L2.lo))) = q11EdgeS005G036082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (-224721600114 : Int) * 549755813888 = (-112360800057 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G036082P04LogY * q11EdgeS005G036082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G036082P04LogY) * q11EdgeS005G036082P04LogP6) / ((1 : Rat) - (q11EdgeS005G036082P04LogY ^ 2))))) + ((q11EdgeS005G036082P04LogUp - q11EdgeS005G036082P04LogDown) / q11EdgeS005G036082P04LogDown)) + ((q11EdgeS005G036082P04LogK : Rat) * L2.hi))) = q11EdgeS005G036082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G036082P04LogValue : QI := ⟨((-224721600117 : Rat) / 1099511627776), ((-112360800057 : Rat) / 549755813888)⟩
theorem q11EdgeS005G036082P04LogValue_exact : logI q11EdgeS005G036082P04LogArgument = q11EdgeS005G036082P04LogValue := by
  refine q11LogI082_exact q11EdgeS005G036082P04LogArgument q11EdgeS005G036082P04LogK q11EdgeS005G036082P04LogPositive q11EdgeS005G036082P04LogValue q11EdgeS005G036082P04LogK_exact q11EdgeS005G036082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082P04LogArgument = N3.frac (376082235759226361479967009603309577989412996041) (461365668752683275891641698903748484426025000000) := by simp only [q11EdgeS005G036082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (461365668752683275891641698903748484426025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 461365668752683275891641698903748484426025000000 < (376082235759226361479967009603309577989412996041 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G036082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G036082P04LogPositive.lo = N3.frac (-224721600117) (1099511627776) := by simp only [q11EdgeS005G036082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G036082P04LogPositive.hi = N3.frac (-112360800057) (549755813888) := by simp only [q11EdgeS005G036082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G036082P04LogValue.lo = N3.frac (-224721600117) (1099511627776) := by simp only [q11EdgeS005G036082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G036082P04LogValue.hi = N3.frac (-112360800057) (549755813888) := by simp only [q11EdgeS005G036082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-224721600117 : Int) * 1099511627776 = (-224721600117 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G036082P04LogPositive.lo = q11EdgeS005G036082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-112360800057 : Int) * 549755813888 = (-112360800057 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G036082P04LogPositive.hi = q11EdgeS005G036082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G036082P04AtanMagnitude : Rat := ((598667980688600392041821 : Rat) / 132961966958450000000000)
def q11EdgeS005G036082P04AtanReduced : Rat := ((132961966958450000000000 : Rat) / 598667980688600392041821)
def q11EdgeS005G036082P04AtanRatio : Rat := ((-66820112854800392041821 : Rat) / 2527633889712851568167284)
def q11EdgeS005G036082P04AtanDown : Rat := ((-14533254075 : Rat) / 549755813888)
def q11EdgeS005G036082P04AtanUp : Rat := ((-29066508149 : Rat) / 1099511627776)
def q11EdgeS005G036082P04AtanIndex : Nat := 1
theorem q11EdgeS005G036082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G036082P04AtanArgument = q11EdgeS005G036082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS005G036082P04AtanArgument = N3.frac (-598667980688600392041821) (132961966958450000000000) := by simp only [q11EdgeS005G036082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (132961966958450000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-598667980688600392041821 : Int) * 1 < (0 : Int) * 132961966958450000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G036082P04AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G036082P04AtanArgument) = N3.frac (598667980688600392041821) (132961966958450000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-598667980688600392041821) (132961966958450000000000))
  have hBridge8 : q11EdgeS005G036082P04AtanMagnitude = N3.frac (598667980688600392041821) (132961966958450000000000) := by simp only [q11EdgeS005G036082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (132961966958450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (132961966958450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (598667980688600392041821 : Int) * 132961966958450000000000 = (598667980688600392041821 : Int) * 132961966958450000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G036082P04AtanArgument) = q11EdgeS005G036082P04AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G036082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS005G036082P04AtanMagnitude = q11EdgeS005G036082P04AtanReduced := by
  have hBridge1 : q11EdgeS005G036082P04AtanMagnitude = N3.frac (598667980688600392041821) (132961966958450000000000) := by simp only [q11EdgeS005G036082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (132961966958450000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 132961966958450000000000 < (598667980688600392041821 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G036082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (132961966958450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (598667980688600392041821 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (598667980688600392041821 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 132961966958450000000000 * (598667980688600392041821 : Int) = (132961966958450000000000 : Int) * 1 * (598667980688600392041821 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G036082P04AtanMagnitude) = N3.frac (132961966958450000000000) (598667980688600392041821) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G036082P04AtanReduced = N3.frac (132961966958450000000000) (598667980688600392041821) := by simp only [q11EdgeS005G036082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (598667980688600392041821 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (598667980688600392041821 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (132961966958450000000000 : Int) * 598667980688600392041821 = (132961966958450000000000 : Int) * 598667980688600392041821 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G036082P04AtanMagnitude) = q11EdgeS005G036082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G036082P04AtanIndex_exact : atIdx q11EdgeS005G036082P04AtanReduced = q11EdgeS005G036082P04AtanIndex := by
  have hBridge1 : q11EdgeS005G036082P04AtanReduced = N3.frac (132961966958450000000000) (598667980688600392041821) := by simp only [q11EdgeS005G036082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (598667980688600392041821 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 598667980688600392041821 ≤ (132961966958450000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G036082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (598667980688600392041821 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (132961966958450000000000 : Int) * 8 < (3 : Int) * 598667980688600392041821 := by decide +kernel
  have hBridge25 : q11EdgeS005G036082P04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G036082P04AtanIndex]
theorem q11EdgeS005G036082P04AtanRatio_exact : (q11EdgeS005G036082P04AtanReduced - (q11EdgeS005G036082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS005G036082P04AtanReduced * ((q11EdgeS005G036082P04AtanIndex : Rat) / 4)) = q11EdgeS005G036082P04AtanRatio := by
  have hBridge1 : q11EdgeS005G036082P04AtanReduced = N3.frac (132961966958450000000000) (598667980688600392041821) := by simp only [q11EdgeS005G036082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G036082P04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G036082P04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G036082P04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G036082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (598667980688600392041821 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2394671922754401568167284 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((132961966958450000000000 : Int) * 4 - (1 : Int) * 598667980688600392041821) * (2394671922754401568167284 : Int) = (-66820112854800392041821 : Int) * 598667980688600392041821 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G036082P04AtanReduced - ((q11EdgeS005G036082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-66820112854800392041821) (2394671922754401568167284) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (598667980688600392041821 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (598667980688600392041821 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (132961966958450000000000 : Int) * (1 : Int) * (598667980688600392041821 : Int) = (33240491739612500000000 : Int) * 598667980688600392041821 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G036082P04AtanReduced * ((q11EdgeS005G036082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (33240491739612500000000) (598667980688600392041821) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (598667980688600392041821 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (598667980688600392041821 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 598667980688600392041821 + (33240491739612500000000 : Int) * 1) * (598667980688600392041821 : Int) = (631908472428212892041821 : Int) * 1 * 598667980688600392041821 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G036082P04AtanReduced * ((q11EdgeS005G036082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (631908472428212892041821) (598667980688600392041821) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2394671922754401568167284 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (598667980688600392041821 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2527633889712851568167284 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (631908472428212892041821 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-66820112854800392041821 : Int) * 598667980688600392041821 * (2527633889712851568167284 : Int) = (-66820112854800392041821 : Int) * 2394671922754401568167284 * (631908472428212892041821 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G036082P04AtanReduced - ((q11EdgeS005G036082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G036082P04AtanReduced * ((q11EdgeS005G036082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-66820112854800392041821) (2527633889712851568167284) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G036082P04AtanRatio = N3.frac (-66820112854800392041821) (2527633889712851568167284) := by simp only [q11EdgeS005G036082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (2527633889712851568167284 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (2527633889712851568167284 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-66820112854800392041821 : Int) * 2527633889712851568167284 = (-66820112854800392041821 : Int) * 2527633889712851568167284 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G036082P04AtanReduced - ((q11EdgeS005G036082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G036082P04AtanReduced * ((q11EdgeS005G036082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G036082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G036082P04AtanDown_exact : rdn q11EdgeS005G036082P04AtanRatio = q11EdgeS005G036082P04AtanDown := by
  have hBridge1 : q11EdgeS005G036082P04AtanRatio = N3.frac (-66820112854800392041821) (2527633889712851568167284) := by simp only [q11EdgeS005G036082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (2527633889712851568167284 : Nat) := by decide +kernel
  have hInt3 : (-29066508150 : Int) * 2527633889712851568167284 ≤ (-66820112854800392041821 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-66820112854800392041821 : Int) * 1099511627776 < ((-29066508150 : Int)+1) * 2527633889712851568167284 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G036082P04AtanRatio) = N3.frac (-29066508150) 1099511627776 := root129_rdn_cert (-29066508150 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G036082P04AtanDown = N3.frac (-14533254075) (549755813888) := by simp only [q11EdgeS005G036082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-29066508150 : Int) * 549755813888 = (-14533254075 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G036082P04AtanRatio) = q11EdgeS005G036082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G036082P04AtanUp_exact : rup q11EdgeS005G036082P04AtanRatio = q11EdgeS005G036082P04AtanUp := by
  have hBridge1 : q11EdgeS005G036082P04AtanRatio = N3.frac (-66820112854800392041821) (2527633889712851568167284) := by simp only [q11EdgeS005G036082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (2527633889712851568167284 : Nat) := by decide +kernel
  have hInt3 : ((-29066508149 : Int)-1) * 2527633889712851568167284 < (-66820112854800392041821 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-66820112854800392041821 : Int) * 1099511627776 ≤ (-29066508149 : Int) * 2527633889712851568167284 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G036082P04AtanRatio) = N3.frac (-29066508149) 1099511627776 := root129_rup_cert (-29066508149 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G036082P04AtanUp = N3.frac (-29066508149) (1099511627776) := by simp only [q11EdgeS005G036082P04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-29066508149 : Int) * 1099511627776 = (-29066508149 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G036082P04AtanRatio) = q11EdgeS005G036082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G036082P04AtanH0 : Rat := ((194127872653721794433644702173179451347755038016249273907374653072608549348939231300435385589447033513205941698399869873 : Rat) / (77 * 2 ^ 390))
def q11EdgeS005G036082P04AtanH1 : Rat := ((642195591811308646139011421050479234660888065165701181823162561307847731384303323312603511942517 : Rat) / (231 * 2 ^ 312))
def q11EdgeS005G036082P04AtanH2 : Rat := ((2124677323331816218637212498167747408764357100925229018007105035396436293 : Rat) / (385 * 2 ^ 234))
def q11EdgeS005G036082P04AtanH3 : Rat := ((1004236535846542403257530209774984275708595227671 : Rat) / (77 * 2 ^ 156))
def q11EdgeS005G036082P04AtanH4 : Rat := ((3322645064674153693491359 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G036082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G036082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G036082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G036082P04AtanP1 : Rat := ((211215474008504105625 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G036082P04AtanP2 : Rat := ((44611976460637073401133202312481156640625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G036082P04AtanP3 : Rat := ((9422739754589686760354412790562718363077691043144045166015625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G036082P04AtanP4 : Rat := ((1990228443724436338749698980296085274591754972649963734729412317962817535400390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G036082P04AtanP5 : Rat := ((420367044126464259575154212498870032182710385989254539355217362232513623261237170788178348541259765625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G036082P04AtanP6 : Rat := ((88788024482724910274745723537260087360620514728272274857801030254657550991838816515909061352238223130946218967437744140625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G036082P04AtanH6_exact : hsum (-q11EdgeS005G036082P04AtanDown ^ 2) 6 0 = q11EdgeS005G036082P04AtanH6 := by
  have hBridge1 : q11EdgeS005G036082P04AtanDown = N3.frac (-14533254075) (549755813888) := by simp only [q11EdgeS005G036082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14533254075 : Int) * (-14533254075 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (211215474008504105625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G036082P04AtanDown * q11EdgeS005G036082P04AtanDown) = N3.frac (211215474008504105625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P04AtanDown ^ 2) = (q11EdgeS005G036082P04AtanDown * q11EdgeS005G036082P04AtanDown) := pow_two q11EdgeS005G036082P04AtanDown
  have hBridge8 : (q11EdgeS005G036082P04AtanDown ^ 2) = N3.frac (211215474008504105625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082P04AtanDown ^ 2)) = N3.frac (-211215474008504105625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (211215474008504105625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082P04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G036082P04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G036082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G036082P04AtanH5_exact : hsum (-q11EdgeS005G036082P04AtanDown ^ 2) 5 1 = q11EdgeS005G036082P04AtanH5 := by
  have hBridge1 : q11EdgeS005G036082P04AtanDown = N3.frac (-14533254075) (549755813888) := by simp only [q11EdgeS005G036082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14533254075 : Int) * (-14533254075 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (211215474008504105625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G036082P04AtanDown * q11EdgeS005G036082P04AtanDown) = N3.frac (211215474008504105625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P04AtanDown ^ 2) = (q11EdgeS005G036082P04AtanDown * q11EdgeS005G036082P04AtanDown) := pow_two q11EdgeS005G036082P04AtanDown
  have hBridge8 : (q11EdgeS005G036082P04AtanDown ^ 2) = N3.frac (211215474008504105625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082P04AtanDown ^ 2)) = N3.frac (-211215474008504105625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (211215474008504105625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082P04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G036082P04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G036082P04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G036082P04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-211215474008504105625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G036082P04AtanDown ^ 2)) * q11EdgeS005G036082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G036082P04AtanDown ^ 2)) * q11EdgeS005G036082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G036082P04AtanDown ^ 2)) * q11EdgeS005G036082P04AtanH6)) = q11EdgeS005G036082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G036082P04AtanDown ^ 2) 5 0 q11EdgeS005G036082P04AtanH6 q11EdgeS005G036082P04AtanH5 q11EdgeS005G036082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_09310f4f2b60144d : q11EdgeS005G036082P04AtanH4 = N3.frac (3322645064674153693491359) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G036082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P04AtanH4_exact : hsum (-q11EdgeS005G036082P04AtanDown ^ 2) 4 2 = q11EdgeS005G036082P04AtanH4 := by
  have hBridge1 : q11EdgeS005G036082P04AtanDown = N3.frac (-14533254075) (549755813888) := by simp only [q11EdgeS005G036082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14533254075 : Int) * (-14533254075 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (211215474008504105625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G036082P04AtanDown * q11EdgeS005G036082P04AtanDown) = N3.frac (211215474008504105625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P04AtanDown ^ 2) = (q11EdgeS005G036082P04AtanDown * q11EdgeS005G036082P04AtanDown) := pow_two q11EdgeS005G036082P04AtanDown
  have hBridge8 : (q11EdgeS005G036082P04AtanDown ^ 2) = N3.frac (211215474008504105625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082P04AtanDown ^ 2)) = N3.frac (-211215474008504105625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (211215474008504105625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082P04AtanH4 = N3.frac (3322645064674153693491359) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_09310f4f2b60144d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G036082P04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G036082P04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-211215474008504105625 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-211215474008504105625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G036082P04AtanDown ^ 2)) * q11EdgeS005G036082P04AtanH5) = N3.frac (-211215474008504105625) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-211215474008504105625 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3322645064674153693491359 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G036082P04AtanDown ^ 2)) * q11EdgeS005G036082P04AtanH5)) = N3.frac (3322645064674153693491359) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3322645064674153693491359 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3322645064674153693491359 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G036082P04AtanDown ^ 2)) * q11EdgeS005G036082P04AtanH5)) = q11EdgeS005G036082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G036082P04AtanDown ^ 2) 4 1 q11EdgeS005G036082P04AtanH5 q11EdgeS005G036082P04AtanH4 q11EdgeS005G036082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3b1c52abd498e1eb : q11EdgeS005G036082P04AtanH3 = N3.frac (1004236535846542403257530209774984275708595227671) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G036082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P04AtanH3_exact : hsum (-q11EdgeS005G036082P04AtanDown ^ 2) 3 3 = q11EdgeS005G036082P04AtanH3 := by
  have hBridge1 : q11EdgeS005G036082P04AtanDown = N3.frac (-14533254075) (549755813888) := by simp only [q11EdgeS005G036082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14533254075 : Int) * (-14533254075 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (211215474008504105625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G036082P04AtanDown * q11EdgeS005G036082P04AtanDown) = N3.frac (211215474008504105625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P04AtanDown ^ 2) = (q11EdgeS005G036082P04AtanDown * q11EdgeS005G036082P04AtanDown) := pow_two q11EdgeS005G036082P04AtanDown
  have hBridge8 : (q11EdgeS005G036082P04AtanDown ^ 2) = N3.frac (211215474008504105625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082P04AtanDown ^ 2)) = N3.frac (-211215474008504105625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (211215474008504105625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082P04AtanH3 = N3.frac (1004236535846542403257530209774984275708595227671) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3b1c52abd498e1eb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G036082P04AtanH4 = N3.frac (3322645064674153693491359) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_09310f4f2b60144d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-211215474008504105625 : Int) * (3322645064674153693491359 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-77977116921907572500444673922900043551199375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G036082P04AtanDown ^ 2)) * q11EdgeS005G036082P04AtanH4) = N3.frac (-77977116921907572500444673922900043551199375) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-77977116921907572500444673922900043551199375 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1004236535846542403257530209774984275708595227671 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G036082P04AtanDown ^ 2)) * q11EdgeS005G036082P04AtanH4)) = N3.frac (1004236535846542403257530209774984275708595227671) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1004236535846542403257530209774984275708595227671 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1004236535846542403257530209774984275708595227671 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G036082P04AtanDown ^ 2)) * q11EdgeS005G036082P04AtanH4)) = q11EdgeS005G036082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G036082P04AtanDown ^ 2) 3 2 q11EdgeS005G036082P04AtanH4 q11EdgeS005G036082P04AtanH3 q11EdgeS005G036082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d10cc9d5f722db7a : q11EdgeS005G036082P04AtanH2 = N3.frac (2124677323331816218637212498167747408764357100925229018007105035396436293) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G036082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P04AtanH2_exact : hsum (-q11EdgeS005G036082P04AtanDown ^ 2) 2 4 = q11EdgeS005G036082P04AtanH2 := by
  have hBridge1 : q11EdgeS005G036082P04AtanDown = N3.frac (-14533254075) (549755813888) := by simp only [q11EdgeS005G036082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14533254075 : Int) * (-14533254075 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (211215474008504105625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G036082P04AtanDown * q11EdgeS005G036082P04AtanDown) = N3.frac (211215474008504105625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P04AtanDown ^ 2) = (q11EdgeS005G036082P04AtanDown * q11EdgeS005G036082P04AtanDown) := pow_two q11EdgeS005G036082P04AtanDown
  have hBridge8 : (q11EdgeS005G036082P04AtanDown ^ 2) = N3.frac (211215474008504105625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082P04AtanDown ^ 2)) = N3.frac (-211215474008504105625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (211215474008504105625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082P04AtanH2 = N3.frac (2124677323331816218637212498167747408764357100925229018007105035396436293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d10cc9d5f722db7a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G036082P04AtanH3 = N3.frac (1004236535846542403257530209774984275708595227671) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3b1c52abd498e1eb
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-211215474008504105625 : Int) * (1004236535846542403257530209774984275708595227671 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-212110295935485578538461482715286118116892500650008196590485106749375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G036082P04AtanDown ^ 2)) * q11EdgeS005G036082P04AtanH3) = N3.frac (-212110295935485578538461482715286118116892500650008196590485106749375) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-212110295935485578538461482715286118116892500650008196590485106749375 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2124677323331816218637212498167747408764357100925229018007105035396436293 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G036082P04AtanDown ^ 2)) * q11EdgeS005G036082P04AtanH3)) = N3.frac (2124677323331816218637212498167747408764357100925229018007105035396436293) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2124677323331816218637212498167747408764357100925229018007105035396436293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2124677323331816218637212498167747408764357100925229018007105035396436293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G036082P04AtanDown ^ 2)) * q11EdgeS005G036082P04AtanH3)) = q11EdgeS005G036082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G036082P04AtanDown ^ 2) 2 3 q11EdgeS005G036082P04AtanH3 q11EdgeS005G036082P04AtanH2 q11EdgeS005G036082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_337ba68d838cd80f : q11EdgeS005G036082P04AtanH1 = N3.frac (642195591811308646139011421050479234660888065165701181823162561307847731384303323312603511942517) (((231 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G036082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P04AtanH1_exact : hsum (-q11EdgeS005G036082P04AtanDown ^ 2) 1 5 = q11EdgeS005G036082P04AtanH1 := by
  have hBridge1 : q11EdgeS005G036082P04AtanDown = N3.frac (-14533254075) (549755813888) := by simp only [q11EdgeS005G036082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14533254075 : Int) * (-14533254075 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (211215474008504105625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G036082P04AtanDown * q11EdgeS005G036082P04AtanDown) = N3.frac (211215474008504105625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P04AtanDown ^ 2) = (q11EdgeS005G036082P04AtanDown * q11EdgeS005G036082P04AtanDown) := pow_two q11EdgeS005G036082P04AtanDown
  have hBridge8 : (q11EdgeS005G036082P04AtanDown ^ 2) = N3.frac (211215474008504105625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082P04AtanDown ^ 2)) = N3.frac (-211215474008504105625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (211215474008504105625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082P04AtanH1 = N3.frac (642195591811308646139011421050479234660888065165701181823162561307847731384303323312603511942517) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_337ba68d838cd80f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G036082P04AtanH2 = N3.frac (2124677323331816218637212498167747408764357100925229018007105035396436293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d10cc9d5f722db7a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-211215474008504105625 : Int) * (2124677323331816218637212498167747408764357100925229018007105035396436293 : Int) * (((77 * 2 ^ 312 : Nat) : Int) : Int) = (-89752945592529860455400502777120769818884816461928045823682431643098503551655707996851089625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G036082P04AtanDown ^ 2)) * q11EdgeS005G036082P04AtanH2) = N3.frac (-89752945592529860455400502777120769818884816461928045823682431643098503551655707996851089625) (((77 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 312 : Nat) : Int) + (-89752945592529860455400502777120769818884816461928045823682431643098503551655707996851089625 : Int) * 3) * (((231 * 2 ^ 312 : Nat) : Int) : Int) = (642195591811308646139011421050479234660888065165701181823162561307847731384303323312603511942517 : Int) * 3 * ((77 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G036082P04AtanDown ^ 2)) * q11EdgeS005G036082P04AtanH2)) = N3.frac (642195591811308646139011421050479234660888065165701181823162561307847731384303323312603511942517) (((231 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (642195591811308646139011421050479234660888065165701181823162561307847731384303323312603511942517 : Int) * ((231 * 2 ^ 312 : Nat) : Int) = (642195591811308646139011421050479234660888065165701181823162561307847731384303323312603511942517 : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G036082P04AtanDown ^ 2)) * q11EdgeS005G036082P04AtanH2)) = q11EdgeS005G036082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G036082P04AtanDown ^ 2) 1 4 q11EdgeS005G036082P04AtanH2 q11EdgeS005G036082P04AtanH1 q11EdgeS005G036082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_342201be9d40de69 : q11EdgeS005G036082P04AtanH0 = N3.frac (194127872653721794433644702173179451347755038016249273907374653072608549348939231300435385589447033513205941698399869873) (((77 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G036082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P04AtanH0_exact : hsum (-q11EdgeS005G036082P04AtanDown ^ 2) 0 6 = q11EdgeS005G036082P04AtanH0 := by
  have hBridge1 : q11EdgeS005G036082P04AtanDown = N3.frac (-14533254075) (549755813888) := by simp only [q11EdgeS005G036082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14533254075 : Int) * (-14533254075 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (211215474008504105625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G036082P04AtanDown * q11EdgeS005G036082P04AtanDown) = N3.frac (211215474008504105625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P04AtanDown ^ 2) = (q11EdgeS005G036082P04AtanDown * q11EdgeS005G036082P04AtanDown) := pow_two q11EdgeS005G036082P04AtanDown
  have hBridge8 : (q11EdgeS005G036082P04AtanDown ^ 2) = N3.frac (211215474008504105625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082P04AtanDown ^ 2)) = N3.frac (-211215474008504105625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (211215474008504105625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082P04AtanH0 = N3.frac (194127872653721794433644702173179451347755038016249273907374653072608549348939231300435385589447033513205941698399869873) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_342201be9d40de69
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G036082P04AtanH1 = N3.frac (642195591811308646139011421050479234660888065165701181823162561307847731384303323312603511942517) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_337ba68d838cd80f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-211215474008504105625 : Int) * (642195591811308646139011421050479234660888065165701181823162561307847731384303323312603511942517 : Int) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (-45213882110199124466407440328277483677917108604447272274536823514367540999022592614118514625830764689121037832119375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G036082P04AtanDown ^ 2)) * q11EdgeS005G036082P04AtanH1) = N3.frac (-45213882110199124466407440328277483677917108604447272274536823514367540999022592614118514625830764689121037832119375) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 390 : Nat) : Int) + (-45213882110199124466407440328277483677917108604447272274536823514367540999022592614118514625830764689121037832119375 : Int) * 1) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (194127872653721794433644702173179451347755038016249273907374653072608549348939231300435385589447033513205941698399869873 : Int) * 1 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G036082P04AtanDown ^ 2)) * q11EdgeS005G036082P04AtanH1)) = N3.frac (194127872653721794433644702173179451347755038016249273907374653072608549348939231300435385589447033513205941698399869873) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (194127872653721794433644702173179451347755038016249273907374653072608549348939231300435385589447033513205941698399869873 : Int) * ((77 * 2 ^ 390 : Nat) : Int) = (194127872653721794433644702173179451347755038016249273907374653072608549348939231300435385589447033513205941698399869873 : Int) * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G036082P04AtanDown ^ 2)) * q11EdgeS005G036082P04AtanH1)) = q11EdgeS005G036082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G036082P04AtanDown ^ 2) 0 5 q11EdgeS005G036082P04AtanH1 q11EdgeS005G036082P04AtanH0 q11EdgeS005G036082P04AtanH1_exact hBridge33
theorem q11EdgeS005G036082P04AtanP0_exact : (q11EdgeS005G036082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G036082P04AtanP0 := by
  have hBridge1 : q11EdgeS005G036082P04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G036082P04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G036082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_14630402d70b41e9 : q11EdgeS005G036082P04AtanP1 = N3.frac (211215474008504105625) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G036082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P04AtanP1_exact : (q11EdgeS005G036082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G036082P04AtanP1 := by
  have hBridge1 : q11EdgeS005G036082P04AtanP1 = N3.frac (211215474008504105625) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_14630402d70b41e9
  have hBridge2 : q11EdgeS005G036082P04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G036082P04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082P04AtanDown = N3.frac (-14533254075) (549755813888) := by simp only [q11EdgeS005G036082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14533254075 : Int) * (-14533254075 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (211215474008504105625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G036082P04AtanDown * q11EdgeS005G036082P04AtanDown) = N3.frac (211215474008504105625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P04AtanDown ^ 2) = (q11EdgeS005G036082P04AtanDown * q11EdgeS005G036082P04AtanDown) := pow_two q11EdgeS005G036082P04AtanDown
  have hBridge10 : (q11EdgeS005G036082P04AtanDown ^ 2) = N3.frac (211215474008504105625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (211215474008504105625 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (211215474008504105625 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G036082P04AtanP0 * (q11EdgeS005G036082P04AtanDown ^ 2)) = N3.frac (211215474008504105625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (211215474008504105625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (211215474008504105625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082P04AtanP0 * (q11EdgeS005G036082P04AtanDown ^ 2)) = q11EdgeS005G036082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P04AtanDown ^ 2) 0 q11EdgeS005G036082P04AtanP0 q11EdgeS005G036082P04AtanP1 q11EdgeS005G036082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5c88f21603d87511 : q11EdgeS005G036082P04AtanP2 = N3.frac (44611976460637073401133202312481156640625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G036082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P04AtanP2_exact : (q11EdgeS005G036082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G036082P04AtanP2 := by
  have hBridge1 : q11EdgeS005G036082P04AtanP2 = N3.frac (44611976460637073401133202312481156640625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5c88f21603d87511
  have hBridge2 : q11EdgeS005G036082P04AtanP1 = N3.frac (211215474008504105625) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_14630402d70b41e9
  have hBridge3 : q11EdgeS005G036082P04AtanDown = N3.frac (-14533254075) (549755813888) := by simp only [q11EdgeS005G036082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14533254075 : Int) * (-14533254075 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (211215474008504105625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G036082P04AtanDown * q11EdgeS005G036082P04AtanDown) = N3.frac (211215474008504105625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P04AtanDown ^ 2) = (q11EdgeS005G036082P04AtanDown * q11EdgeS005G036082P04AtanDown) := pow_two q11EdgeS005G036082P04AtanDown
  have hBridge10 : (q11EdgeS005G036082P04AtanDown ^ 2) = N3.frac (211215474008504105625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (211215474008504105625 : Int) * (211215474008504105625 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (44611976460637073401133202312481156640625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G036082P04AtanP1 * (q11EdgeS005G036082P04AtanDown ^ 2)) = N3.frac (44611976460637073401133202312481156640625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (44611976460637073401133202312481156640625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (44611976460637073401133202312481156640625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082P04AtanP1 * (q11EdgeS005G036082P04AtanDown ^ 2)) = q11EdgeS005G036082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P04AtanDown ^ 2) 1 q11EdgeS005G036082P04AtanP1 q11EdgeS005G036082P04AtanP2 q11EdgeS005G036082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1982797a02d7a9f6 : q11EdgeS005G036082P04AtanP3 = N3.frac (9422739754589686760354412790562718363077691043144045166015625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G036082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P04AtanP3_exact : (q11EdgeS005G036082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G036082P04AtanP3 := by
  have hBridge1 : q11EdgeS005G036082P04AtanP3 = N3.frac (9422739754589686760354412790562718363077691043144045166015625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1982797a02d7a9f6
  have hBridge2 : q11EdgeS005G036082P04AtanP2 = N3.frac (44611976460637073401133202312481156640625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5c88f21603d87511
  have hBridge3 : q11EdgeS005G036082P04AtanDown = N3.frac (-14533254075) (549755813888) := by simp only [q11EdgeS005G036082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14533254075 : Int) * (-14533254075 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (211215474008504105625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G036082P04AtanDown * q11EdgeS005G036082P04AtanDown) = N3.frac (211215474008504105625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P04AtanDown ^ 2) = (q11EdgeS005G036082P04AtanDown * q11EdgeS005G036082P04AtanDown) := pow_two q11EdgeS005G036082P04AtanDown
  have hBridge10 : (q11EdgeS005G036082P04AtanDown ^ 2) = N3.frac (211215474008504105625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (44611976460637073401133202312481156640625 : Int) * (211215474008504105625 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (9422739754589686760354412790562718363077691043144045166015625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G036082P04AtanP2 * (q11EdgeS005G036082P04AtanDown ^ 2)) = N3.frac (9422739754589686760354412790562718363077691043144045166015625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9422739754589686760354412790562718363077691043144045166015625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (9422739754589686760354412790562718363077691043144045166015625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082P04AtanP2 * (q11EdgeS005G036082P04AtanDown ^ 2)) = q11EdgeS005G036082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P04AtanDown ^ 2) 2 q11EdgeS005G036082P04AtanP2 q11EdgeS005G036082P04AtanP3 q11EdgeS005G036082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_afdc864c0889b167 : q11EdgeS005G036082P04AtanP4 = N3.frac (1990228443724436338749698980296085274591754972649963734729412317962817535400390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G036082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P04AtanP4_exact : (q11EdgeS005G036082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G036082P04AtanP4 := by
  have hBridge1 : q11EdgeS005G036082P04AtanP4 = N3.frac (1990228443724436338749698980296085274591754972649963734729412317962817535400390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_afdc864c0889b167
  have hBridge2 : q11EdgeS005G036082P04AtanP3 = N3.frac (9422739754589686760354412790562718363077691043144045166015625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1982797a02d7a9f6
  have hBridge3 : q11EdgeS005G036082P04AtanDown = N3.frac (-14533254075) (549755813888) := by simp only [q11EdgeS005G036082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14533254075 : Int) * (-14533254075 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (211215474008504105625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G036082P04AtanDown * q11EdgeS005G036082P04AtanDown) = N3.frac (211215474008504105625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P04AtanDown ^ 2) = (q11EdgeS005G036082P04AtanDown * q11EdgeS005G036082P04AtanDown) := pow_two q11EdgeS005G036082P04AtanDown
  have hBridge10 : (q11EdgeS005G036082P04AtanDown ^ 2) = N3.frac (211215474008504105625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9422739754589686760354412790562718363077691043144045166015625 : Int) * (211215474008504105625 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (1990228443724436338749698980296085274591754972649963734729412317962817535400390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G036082P04AtanP3 * (q11EdgeS005G036082P04AtanDown ^ 2)) = N3.frac (1990228443724436338749698980296085274591754972649963734729412317962817535400390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1990228443724436338749698980296085274591754972649963734729412317962817535400390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (1990228443724436338749698980296085274591754972649963734729412317962817535400390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082P04AtanP3 * (q11EdgeS005G036082P04AtanDown ^ 2)) = q11EdgeS005G036082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P04AtanDown ^ 2) 3 q11EdgeS005G036082P04AtanP3 q11EdgeS005G036082P04AtanP4 q11EdgeS005G036082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_682ffd7190ab7758 : q11EdgeS005G036082P04AtanP5 = N3.frac (420367044126464259575154212498870032182710385989254539355217362232513623261237170788178348541259765625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G036082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P04AtanP5_exact : (q11EdgeS005G036082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G036082P04AtanP5 := by
  have hBridge1 : q11EdgeS005G036082P04AtanP5 = N3.frac (420367044126464259575154212498870032182710385989254539355217362232513623261237170788178348541259765625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_682ffd7190ab7758
  have hBridge2 : q11EdgeS005G036082P04AtanP4 = N3.frac (1990228443724436338749698980296085274591754972649963734729412317962817535400390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_afdc864c0889b167
  have hBridge3 : q11EdgeS005G036082P04AtanDown = N3.frac (-14533254075) (549755813888) := by simp only [q11EdgeS005G036082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14533254075 : Int) * (-14533254075 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (211215474008504105625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G036082P04AtanDown * q11EdgeS005G036082P04AtanDown) = N3.frac (211215474008504105625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P04AtanDown ^ 2) = (q11EdgeS005G036082P04AtanDown * q11EdgeS005G036082P04AtanDown) := pow_two q11EdgeS005G036082P04AtanDown
  have hBridge10 : (q11EdgeS005G036082P04AtanDown ^ 2) = N3.frac (211215474008504105625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1990228443724436338749698980296085274591754972649963734729412317962817535400390625 : Int) * (211215474008504105625 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (420367044126464259575154212498870032182710385989254539355217362232513623261237170788178348541259765625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G036082P04AtanP4 * (q11EdgeS005G036082P04AtanDown ^ 2)) = N3.frac (420367044126464259575154212498870032182710385989254539355217362232513623261237170788178348541259765625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (420367044126464259575154212498870032182710385989254539355217362232513623261237170788178348541259765625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (420367044126464259575154212498870032182710385989254539355217362232513623261237170788178348541259765625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082P04AtanP4 * (q11EdgeS005G036082P04AtanDown ^ 2)) = q11EdgeS005G036082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P04AtanDown ^ 2) 4 q11EdgeS005G036082P04AtanP4 q11EdgeS005G036082P04AtanP5 q11EdgeS005G036082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f7c630b364281cdd : q11EdgeS005G036082P04AtanP6 = N3.frac (88788024482724910274745723537260087360620514728272274857801030254657550991838816515909061352238223130946218967437744140625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G036082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P04AtanP6_exact : (q11EdgeS005G036082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G036082P04AtanP6 := by
  have hBridge1 : q11EdgeS005G036082P04AtanP6 = N3.frac (88788024482724910274745723537260087360620514728272274857801030254657550991838816515909061352238223130946218967437744140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f7c630b364281cdd
  have hBridge2 : q11EdgeS005G036082P04AtanP5 = N3.frac (420367044126464259575154212498870032182710385989254539355217362232513623261237170788178348541259765625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_682ffd7190ab7758
  have hBridge3 : q11EdgeS005G036082P04AtanDown = N3.frac (-14533254075) (549755813888) := by simp only [q11EdgeS005G036082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14533254075 : Int) * (-14533254075 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (211215474008504105625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G036082P04AtanDown * q11EdgeS005G036082P04AtanDown) = N3.frac (211215474008504105625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P04AtanDown ^ 2) = (q11EdgeS005G036082P04AtanDown * q11EdgeS005G036082P04AtanDown) := pow_two q11EdgeS005G036082P04AtanDown
  have hBridge10 : (q11EdgeS005G036082P04AtanDown ^ 2) = N3.frac (211215474008504105625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (420367044126464259575154212498870032182710385989254539355217362232513623261237170788178348541259765625 : Int) * (211215474008504105625 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (88788024482724910274745723537260087360620514728272274857801030254657550991838816515909061352238223130946218967437744140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G036082P04AtanP5 * (q11EdgeS005G036082P04AtanDown ^ 2)) = N3.frac (88788024482724910274745723537260087360620514728272274857801030254657550991838816515909061352238223130946218967437744140625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (88788024482724910274745723537260087360620514728272274857801030254657550991838816515909061352238223130946218967437744140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (88788024482724910274745723537260087360620514728272274857801030254657550991838816515909061352238223130946218967437744140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082P04AtanP5 * (q11EdgeS005G036082P04AtanDown ^ 2)) = q11EdgeS005G036082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P04AtanDown ^ 2) 5 q11EdgeS005G036082P04AtanP5 q11EdgeS005G036082P04AtanP6 q11EdgeS005G036082P04AtanP5_exact hBridge19
def q11EdgeS005G036082P04AtanSeries : QI := ⟨((-11084950945267091420394669325197219997496845232255555660324071681672903769882766182381291537762070011819663266020272512079428213480423180983985858306222575 : Rat) / (1001 * 2 ^ 507)), ((-11084950944885637526291372331151250511345682645774293415529163547981550848733053994536702148501827203301005025180357190420552382608298814125660043658810897 : Rat) / (1001 * 2 ^ 507))⟩
def q11EdgeS005G036082P04AtanShifted : QI := ⟨((43707982581149004346102908746306794446687171294957711123759741348947459549775357957108259649635932884955840162755100830155816722435036921074555392958498168493103315774533 : Rat) / (477313995361328125 * 2 ^ 507)), ((43707982581330895737352624063872237112356260862824759145622408412585271464144722934309450717995173937228076749144157139547665023845672106514077083298938005606614284538811 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS005G036082P04AtanPositive : QI := ⟨((270438243797527840834546364486819473729243034031000199593089916981737335336320523004934879084791926641747032110418737478646633145909808788222030935074203055367302269987909 : Rat) / (477313995361328125 * 2 ^ 507)), ((270438243797709732226796038300022135026468276823514594646009975002433590809733093139443269228529915017456205147741091536240397209897252943107422520984232516030124107928507 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS005G036082P04AtanValue : QI := ⟨((-743405838713 : Rat) / 549755813888), ((-92925729839 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_399778088b7c7a6f : q11EdgeS005G036082P04AtanSeries.lo = N3.frac (-11084950945267091420394669325197219997496845232255555660324071681672903769882766182381291537762070011819663266020272512079428213480423180983985858306222575) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G036082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_571415b0911fcd1d : q11EdgeS005G036082P04AtanSeries.hi = N3.frac (-11084950944885637526291372331151250511345682645774293415529163547981550848733053994536702148501827203301005025180357190420552382608298814125660043658810897) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G036082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P04AtanSeries_exact : atser q11EdgeS005G036082P04AtanRatio = q11EdgeS005G036082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G036082P04AtanRatio q11EdgeS005G036082P04AtanDown q11EdgeS005G036082P04AtanUp q11EdgeS005G036082P04AtanH0 q11EdgeS005G036082P04AtanP6 q11EdgeS005G036082P04AtanSeries
    q11EdgeS005G036082P04AtanDown_exact q11EdgeS005G036082P04AtanUp_exact q11EdgeS005G036082P04AtanH0_exact q11EdgeS005G036082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082P04AtanDown = N3.frac (-14533254075) (549755813888) := by simp only [q11EdgeS005G036082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G036082P04AtanUp = N3.frac (-29066508149) (1099511627776) := by simp only [q11EdgeS005G036082P04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G036082P04AtanH0 = N3.frac (194127872653721794433644702173179451347755038016249273907374653072608549348939231300435385589447033513205941698399869873) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_342201be9d40de69
  have hBridge7 : q11EdgeS005G036082P04AtanP6 = N3.frac (88788024482724910274745723537260087360620514728272274857801030254657550991838816515909061352238223130946218967437744140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f7c630b364281cdd
  have hInt8 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-14533254075 : Int) * 1 < (0 : Int) * 549755813888 := by decide +kernel
  have hBridge11 : q11EdgeS005G036082P04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (-14533254075 : Int) * (194127872653721794433644702173179451347755038016249273907374653072608549348939231300435385589447033513205941698399869873 : Int) * (((77 * 2 ^ 429 : Nat) : Int) : Int) = (-2821309696315783332869079184960521617006025148351434676230143849319199470705309680224420116892027376802461818502482329811246982475 : Int) * 549755813888 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G036082P04AtanDown * q11EdgeS005G036082P04AtanH0) = N3.frac (-2821309696315783332869079184960521617006025148351434676230143849319199470705309680224420116892027376802461818502482329811246982475) (((77 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G036082P04AtanDown) = N3.frac (14533254075) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-14533254075) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (14533254075 : Int) * (88788024482724910274745723537260087360620514728272274857801030254657550991838816515909061352238223130946218967437744140625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1290378918624761569354457656186708578968594090203260556286656868487700140681661771873012668226841166688583395414356887340545654296875 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G036082P04AtanDown) * q11EdgeS005G036082P04AtanP6) = N3.frac (1290378918624761569354457656186708578968594090203260556286656868487700140681661771873012668226841166688583395414356887340545654296875) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1290378918624761569354457656186708578968594090203260556286656868487700140681661771873012668226841166688583395414356887340545654296875 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (1290378918624761569354457656186708578968594090203260556286656868487700140681661771873012668226841166688583395414356887340545654296875 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G036082P04AtanDown) * q11EdgeS005G036082P04AtanP6) / (13 : Rat)) = N3.frac (1290378918624761569354457656186708578968594090203260556286656868487700140681661771873012668226841166688583395414356887340545654296875) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt33 : ((-2821309696315783332869079184960521617006025148351434676230143849319199470705309680224420116892027376802461818502482329811246982475 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (1290378918624761569354457656186708578968594090203260556286656868487700140681661771873012668226841166688583395414356887340545654296875 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (-11084950945267091420394669325197219997496845232255555660324071681672903769882766182381291537762070011819663266020272512079428213480423180983985858306222575 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G036082P04AtanDown * q11EdgeS005G036082P04AtanH0) - (((-q11EdgeS005G036082P04AtanDown) * q11EdgeS005G036082P04AtanP6) / (13 : Rat))) = N3.frac (-11084950945267091420394669325197219997496845232255555660324071681672903769882766182381291537762070011819663266020272512079428213480423180983985858306222575) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt38 : ((-2821309696315783332869079184960521617006025148351434676230143849319199470705309680224420116892027376802461818502482329811246982475 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (1290378918624761569354457656186708578968594090203260556286656868487700140681661771873012668226841166688583395414356887340545654296875 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (-11084950945267091420195950971729006715816258753202802539162908191781601644214621024634185716097094098951219315113338972409386370586612220333541827544503825 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G036082P04AtanDown * q11EdgeS005G036082P04AtanH0) + (((-q11EdgeS005G036082P04AtanDown) * q11EdgeS005G036082P04AtanP6) / (13 : Rat))) = N3.frac (-11084950945267091420195950971729006715816258753202802539162908191781601644214621024634185716097094098951219315113338972409386370586612220333541827544503825) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-29066508149 : Int) * 549755813888 - (-14533254075 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge44 : (q11EdgeS005G036082P04AtanUp - q11EdgeS005G036082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt48 : ((-11084950945267091420195950971729006715816258753202802539162908191781601644214621024634185716097094098951219315113338972409386370586612220333541827544503825 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 507 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (-11084950944885637526291372331151250511345682645774293415529163547981550848733053994536702148501827203301005025180357190420552382608298814125660043658810897 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G036082P04AtanDown * q11EdgeS005G036082P04AtanH0) + (((-q11EdgeS005G036082P04AtanDown) * q11EdgeS005G036082P04AtanP6) / (13 : Rat))) + (q11EdgeS005G036082P04AtanUp - q11EdgeS005G036082P04AtanDown)) = N3.frac (-11084950944885637526291372331151250511345682645774293415529163547981550848733053994536702148501827203301005025180357190420552382608298814125660043658810897) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G036082P04AtanSeries.lo = N3.frac (-11084950945267091420394669325197219997496845232255555660324071681672903769882766182381291537762070011819663266020272512079428213480423180983985858306222575) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_399778088b7c7a6f
  have hBridge53 : q11EdgeS005G036082P04AtanSeries.hi = N3.frac (-11084950944885637526291372331151250511345682645774293415529163547981550848733053994536702148501827203301005025180357190420552382608298814125660043658810897) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_571415b0911fcd1d
  have hInt54 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt56 : (-11084950945267091420394669325197219997496845232255555660324071681672903769882766182381291537762070011819663266020272512079428213480423180983985858306222575 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (-11084950945267091420394669325197219997496845232255555660324071681672903769882766182381291537762070011819663266020272512079428213480423180983985858306222575 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G036082P04AtanDown * q11EdgeS005G036082P04AtanH0) - (((-q11EdgeS005G036082P04AtanDown) * q11EdgeS005G036082P04AtanP6) / (13 : Rat))) = q11EdgeS005G036082P04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt60 : (-11084950944885637526291372331151250511345682645774293415529163547981550848733053994536702148501827203301005025180357190420552382608298814125660043658810897 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (-11084950944885637526291372331151250511345682645774293415529163547981550848733053994536702148501827203301005025180357190420552382608298814125660043658810897 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G036082P04AtanDown * q11EdgeS005G036082P04AtanH0) + (((-q11EdgeS005G036082P04AtanDown) * q11EdgeS005G036082P04AtanP6) / (13 : Rat))) + (q11EdgeS005G036082P04AtanUp - q11EdgeS005G036082P04AtanDown)) = q11EdgeS005G036082P04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_38df514468a9e2de : q11EdgeS005G036082P04AtanShifted.lo = N3.frac (43707982581149004346102908746306794446687171294957711123759741348947459549775357957108259649635932884955840162755100830155816722435036921074555392958498168493103315774533) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G036082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4bde41af74b2ace5 : q11EdgeS005G036082P04AtanShifted.hi = N3.frac (43707982581330895737352624063872237112356260862824759145622408412585271464144722934309450717995173937228076749144157139547665023845672106514077083298938005606614284538811) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G036082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P04AtanShifted_exact : atanS q11EdgeS005G036082P04AtanReduced = q11EdgeS005G036082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G036082P04AtanReduced q11EdgeS005G036082P04AtanRatio q11EdgeS005G036082P04AtanIndex q11EdgeS005G036082P04AtanSeries q11EdgeS005G036082P04AtanShifted
    q11EdgeS005G036082P04AtanIndex_exact q11EdgeS005G036082P04AtanRatio_exact q11EdgeS005G036082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G036082P04AtanSeries.lo = N3.frac (-11084950945267091420394669325197219997496845232255555660324071681672903769882766182381291537762070011819663266020272512079428213480423180983985858306222575) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_399778088b7c7a6f
  have hBridge9 : q11EdgeS005G036082P04AtanSeries.hi = N3.frac (-11084950944885637526291372331151250511345682645774293415529163547981550848733053994536702148501827203301005025180357190420552382608298814125660043658810897) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_571415b0911fcd1d
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (-11084950945267091420394669325197219997496845232255555660324071681672903769882766182381291537762070011819663266020272512079428213480423180983985858306222575 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (43707982581149004346102908746306794446687171294957711123759741348947459549775357957108259649635932884955840162755100830155816722435036921074555392958498168493103315774533 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G036082P04AtanSeries.lo) = N3.frac (43707982581149004346102908746306794446687171294957711123759741348947459549775357957108259649635932884955840162755100830155816722435036921074555392958498168493103315774533) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt17 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (-11084950944885637526291372331151250511345682645774293415529163547981550848733053994536702148501827203301005025180357190420552382608298814125660043658810897 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (43707982581330895737352624063872237112356260862824759145622408412585271464144722934309450717995173937228076749144157139547665023845672106514077083298938005606614284538811 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G036082P04AtanSeries.hi) = N3.frac (43707982581330895737352624063872237112356260862824759145622408412585271464144722934309450717995173937228076749144157139547665023845672106514077083298938005606614284538811) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G036082P04AtanShifted.lo = N3.frac (43707982581149004346102908746306794446687171294957711123759741348947459549775357957108259649635932884955840162755100830155816722435036921074555392958498168493103315774533) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_38df514468a9e2de
  have hBridge21 : q11EdgeS005G036082P04AtanShifted.hi = N3.frac (43707982581330895737352624063872237112356260862824759145622408412585271464144722934309450717995173937228076749144157139547665023845672106514077083298938005606614284538811) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4bde41af74b2ace5
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (43707982581149004346102908746306794446687171294957711123759741348947459549775357957108259649635932884955840162755100830155816722435036921074555392958498168493103315774533 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (43707982581149004346102908746306794446687171294957711123759741348947459549775357957108259649635932884955840162755100830155816722435036921074555392958498168493103315774533 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G036082P04AtanSeries.lo) = q11EdgeS005G036082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (43707982581330895737352624063872237112356260862824759145622408412585271464144722934309450717995173937228076749144157139547665023845672106514077083298938005606614284538811 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (43707982581330895737352624063872237112356260862824759145622408412585271464144722934309450717995173937228076749144157139547665023845672106514077083298938005606614284538811 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G036082P04AtanSeries.hi) = q11EdgeS005G036082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G036082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_0358078c7c7a1bde : q11EdgeS005G036082P04AtanPositive.lo = N3.frac (270438243797527840834546364486819473729243034031000199593089916981737335336320523004934879084791926641747032110418737478646633145909808788222030935074203055367302269987909) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G036082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7ff022e5ec5124d8 : q11EdgeS005G036082P04AtanPositive.hi = N3.frac (270438243797709732226796038300022135026468276823514594646009975002433590809733093139443269228529915017456205147741091536240397209897252943107422520984232516030124107928507) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G036082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P04AtanPositive_exact : atanP q11EdgeS005G036082P04AtanMagnitude = q11EdgeS005G036082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G036082P04AtanMagnitude q11EdgeS005G036082P04AtanReduced q11EdgeS005G036082P04AtanShifted q11EdgeS005G036082P04AtanPositive
    q11EdgeS005G036082P04AtanReduced_exact q11EdgeS005G036082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082P04AtanMagnitude = N3.frac (598667980688600392041821) (132961966958450000000000) := by simp only [q11EdgeS005G036082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (132961966958450000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 132961966958450000000000 < (598667980688600392041821 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G036082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G036082P04AtanShifted.lo = N3.frac (43707982581149004346102908746306794446687171294957711123759741348947459549775357957108259649635932884955840162755100830155816722435036921074555392958498168493103315774533) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_38df514468a9e2de
  have hBridge24 : q11EdgeS005G036082P04AtanShifted.hi = N3.frac (43707982581330895737352624063872237112356260862824759145622408412585271464144722934309450717995173937228076749144157139547665023845672106514077083298938005606614284538811) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4bde41af74b2ace5
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (43707982581330895737352624063872237112356260862824759145622408412585271464144722934309450717995173937228076749144157139547665023845672106514077083298938005606614284538811 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (270438243797527840834546364486819473729243034031000199593089916981737335336320523004934879084791926641747032110418737478646633145909808788222030935074203055367302269987909 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G036082P04AtanShifted.hi) = N3.frac (270438243797527840834546364486819473729243034031000199593089916981737335336320523004934879084791926641747032110418737478646633145909808788222030935074203055367302269987909) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (43707982581149004346102908746306794446687171294957711123759741348947459549775357957108259649635932884955840162755100830155816722435036921074555392958498168493103315774533 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (270438243797709732226796038300022135026468276823514594646009975002433590809733093139443269228529915017456205147741091536240397209897252943107422520984232516030124107928507 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G036082P04AtanShifted.lo) = N3.frac (270438243797709732226796038300022135026468276823514594646009975002433590809733093139443269228529915017456205147741091536240397209897252943107422520984232516030124107928507) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G036082P04AtanPositive.lo = N3.frac (270438243797527840834546364486819473729243034031000199593089916981737335336320523004934879084791926641747032110418737478646633145909808788222030935074203055367302269987909) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0358078c7c7a1bde
  have hBridge46 : q11EdgeS005G036082P04AtanPositive.hi = N3.frac (270438243797709732226796038300022135026468276823514594646009975002433590809733093139443269228529915017456205147741091536240397209897252943107422520984232516030124107928507) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7ff022e5ec5124d8
  have hInt47 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (270438243797527840834546364486819473729243034031000199593089916981737335336320523004934879084791926641747032110418737478646633145909808788222030935074203055367302269987909 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (270438243797527840834546364486819473729243034031000199593089916981737335336320523004934879084791926641747032110418737478646633145909808788222030935074203055367302269987909 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G036082P04AtanShifted.hi) = q11EdgeS005G036082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (270438243797709732226796038300022135026468276823514594646009975002433590809733093139443269228529915017456205147741091536240397209897252943107422520984232516030124107928507 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (270438243797709732226796038300022135026468276823514594646009975002433590809733093139443269228529915017456205147741091536240397209897252943107422520984232516030124107928507 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G036082P04AtanShifted.lo) = q11EdgeS005G036082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G036082P04AtanValue_exact : atanI q11EdgeS005G036082P04AtanArgument = q11EdgeS005G036082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G036082P04AtanArgument q11EdgeS005G036082P04AtanMagnitude q11EdgeS005G036082P04AtanPositive q11EdgeS005G036082P04AtanValue
    q11EdgeS005G036082P04AtanMagnitude_exact q11EdgeS005G036082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082P04AtanArgument = N3.frac (-598667980688600392041821) (132961966958450000000000) := by simp only [q11EdgeS005G036082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (132961966958450000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-598667980688600392041821 : Int) * 1 < (0 : Int) * 132961966958450000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G036082P04AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G036082P04AtanPositive.lo = N3.frac (270438243797527840834546364486819473729243034031000199593089916981737335336320523004934879084791926641747032110418737478646633145909808788222030935074203055367302269987909) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0358078c7c7a1bde
  have hBridge10 : q11EdgeS005G036082P04AtanPositive.hi = N3.frac (270438243797709732226796038300022135026468276823514594646009975002433590809733093139443269228529915017456205147741091536240397209897252943107422520984232516030124107928507) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7ff022e5ec5124d8
  have hBridge11 : (-q11EdgeS005G036082P04AtanPositive.hi) = N3.frac (-270438243797709732226796038300022135026468276823514594646009975002433590809733093139443269228529915017456205147741091536240397209897252943107422520984232516030124107928507) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (270438243797709732226796038300022135026468276823514594646009975002433590809733093139443269228529915017456205147741091536240397209897252943107422520984232516030124107928507) (((477313995361328125 * 2 ^ 507 : Nat) : Int)))
  have hInt12 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : (-1486811677426 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) ≤ (-270438243797709732226796038300022135026468276823514594646009975002433590809733093139443269228529915017456205147741091536240397209897252943107422520984232516030124107928507 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 47943526779289253554831769653073573181293915027424190215344697367957704131162527871975048045570483930461881220544596412461459572104189600500620220114228640227360996589568 rfl
  have hInt14 : (-270438243797709732226796038300022135026468276823514594646009975002433590809733093139443269228529915017456205147741091536240397209897252943107422520984232516030124107928507 : Int) * 1099511627776 < ((-1486811677426 : Int)+1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 152048172348154472756398875276395833030184276384264521593296334093482110944586936815412242141089065709921271294817197476712519541813735109361553615149771359772639003410431 rfl
  have hBridge15 : (rdn (-q11EdgeS005G036082P04AtanPositive.hi)) = N3.frac (-1486811677426) 1099511627776 := root129_rdn_cert (-1486811677426 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G036082P04AtanPositive.lo) = N3.frac (-270438243797527840834546364486819473729243034031000199593089916981737335336320523004934879084791926641747032110418737478646633145909808788222030935074203055367302269987909) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (270438243797527840834546364486819473729243034031000199593089916981737335336320523004934879084791926641747032110418737478646633145909808788222030935074203055367302269987909) (((477313995361328125 * 2 ^ 507 : Nat) : Int)))
  have hInt17 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((-1486811677424 : Int)-1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) < (-270438243797527840834546364486819473729243034031000199593089916981737335336320523004934879084791926641747032110418737478646633145909808788222030935074203055367302269987909 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 47943528422727292203100207410926621884130056163790134742808218346322367268496379655217970082670038931230239002300782265015224422119830237749084962344827559774343571439615 rfl
  have hInt19 : (-270438243797527840834546364486819473729243034031000199593089916981737335336320523004934879084791926641747032110418737478646633145909808788222030935074203055367302269987909 : Int) * 1099511627776 ≤ (-1486811677424 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 152048170704716434108130437518542784327348135247898577065832813115117447807253085032169320103989510709152913513061011624158754691798094472113088872919172440225656428560384 rfl
  have hBridge20 : (rup (-q11EdgeS005G036082P04AtanPositive.lo)) = N3.frac (-1486811677424) 1099511627776 := root129_rup_cert (-1486811677424 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G036082P04AtanValue.lo = N3.frac (-743405838713) (549755813888) := by simp only [q11EdgeS005G036082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G036082P04AtanValue.hi = N3.frac (-92925729839) (68719476736) := by simp only [q11EdgeS005G036082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1486811677426 : Int) * 549755813888 = (-743405838713 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G036082P04AtanPositive.hi)) = q11EdgeS005G036082P04AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1486811677424 : Int) * 68719476736 = (-92925729839 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G036082P04AtanPositive.lo)) = q11EdgeS005G036082P04AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G036082P04 : EV := ⟨⟨((777075205789 : Rat) / 1099511627776), ((24283600181 : Rat) / 34359738368)⟩, ⟨((-224721600117 : Rat) / 2199023255552), ((-112360800057 : Rat) / 1099511627776)⟩, ⟨((-743405838713 : Rat) / 549755813888), ((-92925729839 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS005G036082P04AtU_exact : edge q11EdgeS005G036082P04U q11EdgeS005G036082Y = q11EdgeS005G036082P04 := by
  refine q11Edge082_exact q11EdgeS005G036082P04U q11EdgeS005G036082Y q11EdgeS005G036082P04LogArgument q11EdgeS005G036082P04AtanArgument q11EdgeS005G036082P04LogValue q11EdgeS005G036082P04AtanValue q11EdgeS005G036082P04
    q11EdgeS005G036082P04LogArgument_exact q11EdgeS005G036082P04AtanArgument_exact q11EdgeS005G036082P04LogValue_exact q11EdgeS005G036082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082P04U = N3.frac (-598667980688600392041821) (679239036534770486605000) := by simp only [q11EdgeS005G036082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-598667980688600392041821 : Int) * 1 < (0 : Int) * 679239036534770486605000 := by decide +kernel
  have hBridge19 : q11EdgeS005G036082P04U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (135847807306954097321 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 135847807306954097321 ≤ (26592393391690000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G036082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G036082P04LogValue.lo = N3.frac (-224721600117) (1099511627776) := by simp only [q11EdgeS005G036082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G036082P04LogValue.hi = N3.frac (-112360800057) (549755813888) := by simp only [q11EdgeS005G036082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-224721600117 : Int) * (2199023255552 : Int) = (-224721600117 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P04LogValue.lo) = N3.frac (-224721600117) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-112360800057 : Int) * (1099511627776 : Int) = (-112360800057 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P04LogValue.hi) = N3.frac (-112360800057) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G036082P04AtanValue.lo = N3.frac (-743405838713) (549755813888) := by simp only [q11EdgeS005G036082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G036082P04AtanValue.hi = N3.frac (-92925729839) (68719476736) := by simp only [q11EdgeS005G036082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-112360800057 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1211872427833 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1211872427833) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (746831218709347432149627153940480000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-598667980688600392041821 : Int) * (-1211872427833 : Int) * (746831218709347432149627153940480000 : Int) = (725509219222973716250477227340403893 : Int) * 679239036534770486605000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G036082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P04LogValue.hi) - (1 : Rat))) = N3.frac (725509219222973716250477227340403893) (746831218709347432149627153940480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (583461889616677681366896214016 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (26592393391690000000 : Int) * (-743405838713 : Int) * (583461889616677681366896214016 : Int) = (-154444847755744868550741953125 : Int) * 135847807306954097321 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G036082Y * q11EdgeS005G036082P04AtanValue.lo) = N3.frac (-154444847755744868550741953125) (583461889616677681366896214016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (746831218709347432149627153940480000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (583461889616677681366896214016 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (746831218709347432149627153940480000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((725509219222973716250477227340403893 : Int) * 583461889616677681366896214016 + (-154444847755744868550741953125 : Int) * 746831218709347432149627153940480000) * (746831218709347432149627153940480000 : Int) = (527819814095620284505527527340403893 : Int) * 746831218709347432149627153940480000 * 583461889616677681366896214016 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G036082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G036082Y * q11EdgeS005G036082P04AtanValue.lo)) = N3.frac (527819814095620284505527527340403893) (746831218709347432149627153940480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-224721600117 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2423744855669 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P04LogValue.lo) - (1 : Rat)) = N3.frac (-2423744855669) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (1493662437418694864299254307880960000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-598667980688600392041821 : Int) * (-2423744855669 : Int) * (1493662437418694864299254307880960000 : Int) = (1451018438447743436443020255856933249 : Int) * 679239036534770486605000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G036082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P04LogValue.lo) - (1 : Rat))) = N3.frac (1451018438447743436443020255856933249) (1493662437418694864299254307880960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (72932736202084710170862026752 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (26592393391690000000 : Int) * (-92925729839 : Int) * (72932736202084710170862026752 : Int) = (-19305605969442139434671171875 : Int) * 135847807306954097321 * 68719476736 := by decide +kernel
  have hBridge72 : (q11EdgeS005G036082Y * q11EdgeS005G036082P04AtanValue.hi) = N3.frac (-19305605969442139434671171875) (72932736202084710170862026752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1493662437418694864299254307880960000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (72932736202084710170862026752 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1493662437418694864299254307880960000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((1451018438447743436443020255856933249 : Int) * 72932736202084710170862026752 + (-19305605969442139434671171875 : Int) * 1493662437418694864299254307880960000) * (1493662437418694864299254307880960000 : Int) = (1055639628193568420820954655856933249 : Int) * 1493662437418694864299254307880960000 * 72932736202084710170862026752 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G036082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G036082Y * q11EdgeS005G036082P04AtanValue.hi)) = N3.frac (1055639628193568420820954655856933249) (1493662437418694864299254307880960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (746831218709347432149627153940480000 : Nat) := by decide +kernel
  have hInt79 : (777075205789 : Int) * 746831218709347432149627153940480000 ≤ (527819814095620284505527527340403893 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (527819814095620284505527527340403893 : Int) * 1099511627776 < ((777075205789 : Int)+1) * 746831218709347432149627153940480000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G036082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G036082Y * q11EdgeS005G036082P04AtanValue.lo))) = N3.frac (777075205789) 1099511627776 := root129_rdn_cert (777075205789 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1493662437418694864299254307880960000 : Nat) := by decide +kernel
  have hInt83 : ((777075205792 : Int)-1) * 1493662437418694864299254307880960000 < (1055639628193568420820954655856933249 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (1055639628193568420820954655856933249 : Int) * 1099511627776 ≤ (777075205792 : Int) * 1493662437418694864299254307880960000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G036082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G036082Y * q11EdgeS005G036082P04AtanValue.hi))) = N3.frac (777075205792) 1099511627776 := root129_rup_cert (777075205792 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G036082P04.g.lo = N3.frac (777075205789) (1099511627776) := by simp only [q11EdgeS005G036082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (777075205789 : Int) * 1099511627776 = (777075205789 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G036082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G036082Y * q11EdgeS005G036082P04AtanValue.lo))) = q11EdgeS005G036082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G036082P04.g.hi = N3.frac (24283600181) (34359738368) := by simp only [q11EdgeS005G036082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (777075205792 : Int) * 34359738368 = (24283600181 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G036082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G036082Y * q11EdgeS005G036082P04AtanValue.hi))) = q11EdgeS005G036082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G036082P04.l.lo = N3.frac (-224721600117) (2199023255552) := by simp only [q11EdgeS005G036082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-224721600117 : Int) * 2199023255552 = (-224721600117 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P04LogValue.lo) = q11EdgeS005G036082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G036082P04.l.hi = N3.frac (-112360800057) (1099511627776) := by simp only [q11EdgeS005G036082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-112360800057 : Int) * 1099511627776 = (-112360800057 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P04LogValue.hi) = q11EdgeS005G036082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G036082P04.a.lo = N3.frac (-743405838713) (549755813888) := by simp only [q11EdgeS005G036082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-743405838713 : Int) * 549755813888 = (-743405838713 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G036082P04AtanValue.lo = q11EdgeS005G036082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G036082P04.a.hi = N3.frac (-92925729839) (68719476736) := by simp only [q11EdgeS005G036082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-92925729839 : Int) * 68719476736 = (-92925729839 : Int) * 68719476736 := by decide +kernel
  have hBridge115 : q11EdgeS005G036082P04AtanValue.hi = q11EdgeS005G036082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G036082P04_exact : edge (q11EdgeS005G036082X - pinnedEdge 4) q11EdgeS005G036082Y = q11EdgeS005G036082P04 := by
  rw [q11EdgeS005G036082P04U_exact]
  exact q11EdgeS005G036082P04AtU_exact

end Li2Lean.P0.Q11Data
end
