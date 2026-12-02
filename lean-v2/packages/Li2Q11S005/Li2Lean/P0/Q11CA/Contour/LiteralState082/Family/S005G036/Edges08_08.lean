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

def q11EdgeS005G036082P08U : Rat := ((-938287498955985635344321 : Rat) / 679239036534770486605000)
def q11EdgeS005G036082P08LogArgument : Rat := ((898062315354538694280261576682401084776226951041 : Rat) / 461365668752683275891641698903748484426025000000)
def q11EdgeS005G036082P08AtanArgument : Rat := ((-134041071279426519334903 : Rat) / 18994566708350000000000)
theorem q11EdgeS005G036082P08U_exact : q11EdgeS005G036082X - pinnedEdge 8 = q11EdgeS005G036082P08U := by
  have hBridge1 : q11EdgeS005G036082X = N3.frac (-89238703287522527088071) (679239036534770486605000) := by simp only [q11EdgeS005G036082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-89238703287522527088071 : Int) * 32 - (40 : Int) * 679239036534770486605000) * (679239036534770486605000 : Int) = (-938287498955985635344321 : Int) * 679239036534770486605000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G036082X - pinnedEdge 8) = N3.frac (-938287498955985635344321) (679239036534770486605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G036082P08U = N3.frac (-938287498955985635344321) (679239036534770486605000) := by simp only [q11EdgeS005G036082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-938287498955985635344321 : Int) * 679239036534770486605000 = (-938287498955985635344321 : Int) * 679239036534770486605000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G036082X - pinnedEdge 8) = q11EdgeS005G036082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G036082P08LogArgument_exact : q11EdgeS005G036082P08U ^ 2 + q11EdgeS005G036082Y ^ 2 = q11EdgeS005G036082P08LogArgument := by
  have hBridge1 : q11EdgeS005G036082P08U = N3.frac (-938287498955985635344321) (679239036534770486605000) := by simp only [q11EdgeS005G036082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (461365668752683275891641698903748484426025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-938287498955985635344321 : Int) * (-938287498955985635344321 : Int) * (461365668752683275891641698903748484426025000000 : Int) = (880383430697078744736235174182401084776226951041 : Int) * 679239036534770486605000 * 679239036534770486605000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082P08U * q11EdgeS005G036082P08U) = N3.frac (880383430697078744736235174182401084776226951041) (461365668752683275891641698903748484426025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P08U ^ 2) = (q11EdgeS005G036082P08U * q11EdgeS005G036082P08U) := pow_two q11EdgeS005G036082P08U
  have hBridge8 : (q11EdgeS005G036082P08U ^ 2) = N3.frac (880383430697078744736235174182401084776226951041) (461365668752683275891641698903748484426025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((880383430697078744736235174182401084776226951041 : Int) * 18454626750107331035665667956149939377041 + (707155386298397981761056100000000000000 : Int) * 461365668752683275891641698903748484426025000000) * (461365668752683275891641698903748484426025000000 : Int) = (898062315354538694280261576682401084776226951041 : Int) * 461365668752683275891641698903748484426025000000 * 18454626750107331035665667956149939377041 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G036082P08U ^ 2) + (q11EdgeS005G036082Y ^ 2)) = N3.frac (898062315354538694280261576682401084776226951041) (461365668752683275891641698903748484426025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G036082P08LogArgument = N3.frac (898062315354538694280261576682401084776226951041) (461365668752683275891641698903748484426025000000) := by simp only [q11EdgeS005G036082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (461365668752683275891641698903748484426025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (461365668752683275891641698903748484426025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (898062315354538694280261576682401084776226951041 : Int) * 461365668752683275891641698903748484426025000000 = (898062315354538694280261576682401084776226951041 : Int) * 461365668752683275891641698903748484426025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G036082P08U ^ 2) + (q11EdgeS005G036082Y ^ 2)) = q11EdgeS005G036082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G036082P08AtanArgument_exact : q11EdgeS005G036082P08U / q11EdgeS005G036082Y = q11EdgeS005G036082P08AtanArgument := by
  have hBridge1 : q11EdgeS005G036082P08U = N3.frac (-938287498955985635344321) (679239036534770486605000) := by simp only [q11EdgeS005G036082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082Y = N3.frac (26592393391690000000) (135847807306954097321) := by simp only [q11EdgeS005G036082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (18994566708350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (26592393391690000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-938287498955985635344321 : Int) * 135847807306954097321 * (18994566708350000000000 : Int) = (-134041071279426519334903 : Int) * 679239036534770486605000 * (26592393391690000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082P08U / q11EdgeS005G036082Y) = N3.frac (-134041071279426519334903) (18994566708350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G036082P08AtanArgument = N3.frac (-134041071279426519334903) (18994566708350000000000) := by simp only [q11EdgeS005G036082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (18994566708350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (18994566708350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-134041071279426519334903 : Int) * 18994566708350000000000 = (-134041071279426519334903 : Int) * 18994566708350000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G036082P08U / q11EdgeS005G036082Y) = q11EdgeS005G036082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G036082P08LogK : Int := 1
def q11EdgeS005G036082P08LogDown : Rat := ((1070116422911 : Rat) / 1099511627776)
def q11EdgeS005G036082P08LogUp : Rat := ((4180142277 : Rat) / 4294967296)
def q11EdgeS005G036082P08LogY : Rat := ((-29395204865 : Rat) / 2169628050687)
theorem q11EdgeS005G036082P08LogK_exact : logRed q11EdgeS005G036082P08LogArgument = q11EdgeS005G036082P08LogK := by
  have hBridge1 : q11EdgeS005G036082P08LogArgument = N3.frac (898062315354538694280261576682401084776226951041) (461365668752683275891641698903748484426025000000) := by simp only [q11EdgeS005G036082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (461365668752683275891641698903748484426025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-92033938280930561572075303493706618063767573439 : Int) * 898062315354538694280261576682401084776226951041 + (179146861809683606485082877048787124855081045281 : Int) * 461365668752683275891641698903748484426025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G036082P08LogArgument.num = (898062315354538694280261576682401084776226951041 : Int) ∧ q11EdgeS005G036082P08LogArgument.den = (461365668752683275891641698903748484426025000000 : Nat) := N3.canonical hInt2 (-92033938280930561572075303493706618063767573439) (179146861809683606485082877048787124855081045281) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 159 ≤ 898062315354538694280261576682401084776226951041 := by decide +kernel
  have hInt6 : (898062315354538694280261576682401084776226951041 : Nat) < 2 ^ (159 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 898062315354538694280261576682401084776226951041 = 159 := N3.log2 hInt5 hInt6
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
  have hInt21 : (898062315354538694280261576682401084776226951041 : Int) * 1 * (922731337505366551783283397807496968852050000000 : Int) = (898062315354538694280261576682401084776226951041 : Int) * 461365668752683275891641698903748484426025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G036082P08LogArgument / pow2z (1 : Int)) = N3.frac (898062315354538694280261576682401084776226951041) (922731337505366551783283397807496968852050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (898062315354538694280261576682401084776226951041 : Int) * 3 ≤ (4 : Int) * 922731337505366551783283397807496968852050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G036082P08LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (922731337505366551783283397807496968852050000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 922731337505366551783283397807496968852050000000 ≤ (898062315354538694280261576682401084776226951041 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G036082P08LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (159 : Int) - 158 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G036082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G036082P08LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 898062315354538694280261576682401084776226951041 : Int) - (Nat.log2 461365668752683275891641698903748484426025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G036082P08LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G036082P08LogDown_exact : rdn (q11EdgeS005G036082P08LogArgument / pow2z q11EdgeS005G036082P08LogK) = q11EdgeS005G036082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G036082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G036082P08LogK]
  have hBridge8 : pow2z q11EdgeS005G036082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082P08LogArgument = N3.frac (898062315354538694280261576682401084776226951041) (461365668752683275891641698903748484426025000000) := by simp only [q11EdgeS005G036082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (461365668752683275891641698903748484426025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (922731337505366551783283397807496968852050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (898062315354538694280261576682401084776226951041 : Int) * 1 * (922731337505366551783283397807496968852050000000 : Int) = (898062315354538694280261576682401084776226951041 : Int) * 461365668752683275891641698903748484426025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082P08LogArgument / pow2z q11EdgeS005G036082P08LogK) = N3.frac (898062315354538694280261576682401084776226951041) (922731337505366551783283397807496968852050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (922731337505366551783283397807496968852050000000 : Nat) := by decide +kernel
  have hInt17 : (1070116422911 : Int) * 922731337505366551783283397807496968852050000000 ≤ (898062315354538694280261576682401084776226951041 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (898062315354538694280261576682401084776226951041 : Int) * 1099511627776 < ((1070116422911 : Int)+1) * 922731337505366551783283397807496968852050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G036082P08LogArgument / pow2z q11EdgeS005G036082P08LogK)) = N3.frac (1070116422911) 1099511627776 := root129_rdn_cert (1070116422911 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G036082P08LogDown = N3.frac (1070116422911) (1099511627776) := by simp only [q11EdgeS005G036082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1070116422911 : Int) * 1099511627776 = (1070116422911 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G036082P08LogArgument / pow2z q11EdgeS005G036082P08LogK)) = q11EdgeS005G036082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G036082P08LogUp_exact : rup (q11EdgeS005G036082P08LogArgument / pow2z q11EdgeS005G036082P08LogK) = q11EdgeS005G036082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G036082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G036082P08LogK]
  have hBridge8 : pow2z q11EdgeS005G036082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082P08LogArgument = N3.frac (898062315354538694280261576682401084776226951041) (461365668752683275891641698903748484426025000000) := by simp only [q11EdgeS005G036082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (461365668752683275891641698903748484426025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (922731337505366551783283397807496968852050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (898062315354538694280261576682401084776226951041 : Int) * 1 * (922731337505366551783283397807496968852050000000 : Int) = (898062315354538694280261576682401084776226951041 : Int) * 461365668752683275891641698903748484426025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082P08LogArgument / pow2z q11EdgeS005G036082P08LogK) = N3.frac (898062315354538694280261576682401084776226951041) (922731337505366551783283397807496968852050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (922731337505366551783283397807496968852050000000 : Nat) := by decide +kernel
  have hInt17 : ((1070116422912 : Int)-1) * 922731337505366551783283397807496968852050000000 < (898062315354538694280261576682401084776226951041 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (898062315354538694280261576682401084776226951041 : Int) * 1099511627776 ≤ (1070116422912 : Int) * 922731337505366551783283397807496968852050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G036082P08LogArgument / pow2z q11EdgeS005G036082P08LogK)) = N3.frac (1070116422912) 1099511627776 := root129_rup_cert (1070116422912 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G036082P08LogUp = N3.frac (4180142277) (4294967296) := by simp only [q11EdgeS005G036082P08LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4294967296 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1070116422912 : Int) * 4294967296 = (4180142277 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G036082P08LogArgument / pow2z q11EdgeS005G036082P08LogK)) = q11EdgeS005G036082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G036082P08LogY_exact : logCoordinate q11EdgeS005G036082P08LogDown = q11EdgeS005G036082P08LogY := by
  have hBridge1 : q11EdgeS005G036082P08LogDown = N3.frac (1070116422911) (1099511627776) := by simp only [q11EdgeS005G036082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1070116422911 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-29395204865 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G036082P08LogDown - (1 : Rat)) = N3.frac (-29395204865) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1070116422911 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2169628050687 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G036082P08LogDown + (1 : Rat)) = N3.frac (2169628050687) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2169628050687 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2169628050687 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-29395204865 : Int) * 1099511627776 * (2169628050687 : Int) = (-29395204865 : Int) * 1099511627776 * (2169628050687 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G036082P08LogDown - (1 : Rat)) / (q11EdgeS005G036082P08LogDown + (1 : Rat))) = N3.frac (-29395204865) (2169628050687) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G036082P08LogDown = ((q11EdgeS005G036082P08LogDown - (1 : Rat)) / (q11EdgeS005G036082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G036082P08LogDown = N3.frac (-29395204865) (2169628050687) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G036082P08LogY = N3.frac (-29395204865) (2169628050687) := by simp only [q11EdgeS005G036082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2169628050687 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2169628050687 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-29395204865 : Int) * 2169628050687 = (-29395204865 : Int) * 2169628050687 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G036082P08LogDown = q11EdgeS005G036082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G036082P08LogH0 : Rat := ((59326525888556263825698166313739642972892615994174596842956392302633715022969866950346298384577951307277787439060164802865716 : Rat) / 59322895682049262260157846916757209199919514698797393109576555531499234990310402874703906748687059117770596104320844820391791)
def q11EdgeS005G036082P08LogH1 : Rat := ((4201248286477635250548876558156048250262468899927746958155221326746961862327962166623308776159016133 : Rat) / 12602356690331716753646374034616402692667954756700060886830864928444294628051394735345729523134365039)
def q11EdgeS005G036082P08LogH2 : Rat := ((2677553396509371000916406944122967970669869842775615367796286131315097242656 : Rat) / 13386011616962111526091975243501914009881590722494156194996365857330311930155)
def q11EdgeS005G036082P08LogH3 : Rat := ((81259582790364612809440710859697670949420920525757 : Rat) / 568735868734495002406612787251589530170075270981999)
def q11EdgeS005G036082P08LogH4 : Rat := ((1918071161638077175181692 : Rat) / 17260048220535528617630553)
def q11EdgeS005G036082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G036082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G036082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G036082P08LogP1 : Rat := ((864078069055319668225 : Rat) / 4707285878327871441171969)
def q11EdgeS005G036082P08LogP2 : Rat := ((746630909422369785198217580742524074650625 : Rat) / 22158540340305000093764134568243747928704231336961)
def q11EdgeS005G036082P08LogP3 : Rat := ((645147394510698563593796152320281701038162480601872707788890625 : Rat) / 104306584028276193709807599300014914362713693941512905415556097589586846209)
def q11EdgeS005G036082P08LogP4 : Rat := ((557457714904874954491756110427531748583730279186685913620564467410766927715812890625 : Rat) / 491000910012924029362845741608431273740309925585716657928475256952375115378625768909573877524715521)
def q11EdgeS005G036082P08LogP5 : Rat := ((481686985874995245201703816234768319278890663693768527428252231269079551584129634530599529320553212890625 : Rat) / 2311281649949971256889266762990540618178682390862236095178307358370100064557548163949502860338456848744308939129383564430849)
def q11EdgeS005G036082P08LogP6 : Rat := ((416215160643942931104974747330080238303703069278889019274767051977205404265622077145641987265235771778631321613692168212890625 : Rat) / 10879863471647842349584179091165256577629006036969075884875606533081569795920061248056547601534748978665491154136568565933880943915221768675017671681)
theorem q11EdgeS005G036082P08LogH6_exact : hsum (q11EdgeS005G036082P08LogY ^ 2) 6 0 = q11EdgeS005G036082P08LogH6 := by
  have hBridge1 : q11EdgeS005G036082P08LogY = N3.frac (-29395204865) (2169628050687) := by simp only [q11EdgeS005G036082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2169628050687 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2169628050687 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4707285878327871441171969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-29395204865 : Int) * (-29395204865 : Int) * (4707285878327871441171969 : Int) = (864078069055319668225 : Int) * 2169628050687 * 2169628050687 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082P08LogY * q11EdgeS005G036082P08LogY) = N3.frac (864078069055319668225) (4707285878327871441171969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P08LogY ^ 2) = (q11EdgeS005G036082P08LogY * q11EdgeS005G036082P08LogY) := pow_two q11EdgeS005G036082P08LogY
  have hBridge8 : (q11EdgeS005G036082P08LogY ^ 2) = N3.frac (864078069055319668225) (4707285878327871441171969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082P08LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G036082P08LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G036082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G036082P08LogH5_exact : hsum (q11EdgeS005G036082P08LogY ^ 2) 5 1 = q11EdgeS005G036082P08LogH5 := by
  have hBridge1 : q11EdgeS005G036082P08LogY = N3.frac (-29395204865) (2169628050687) := by simp only [q11EdgeS005G036082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2169628050687 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2169628050687 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4707285878327871441171969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-29395204865 : Int) * (-29395204865 : Int) * (4707285878327871441171969 : Int) = (864078069055319668225 : Int) * 2169628050687 * 2169628050687 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082P08LogY * q11EdgeS005G036082P08LogY) = N3.frac (864078069055319668225) (4707285878327871441171969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P08LogY ^ 2) = (q11EdgeS005G036082P08LogY * q11EdgeS005G036082P08LogY) := pow_two q11EdgeS005G036082P08LogY
  have hBridge8 : (q11EdgeS005G036082P08LogY ^ 2) = N3.frac (864078069055319668225) (4707285878327871441171969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082P08LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G036082P08LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G036082P08LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G036082P08LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4707285878327871441171969 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (864078069055319668225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4707285878327871441171969 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G036082P08LogY ^ 2) * q11EdgeS005G036082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G036082P08LogY ^ 2) * q11EdgeS005G036082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G036082P08LogY ^ 2) * q11EdgeS005G036082P08LogH6)) = q11EdgeS005G036082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G036082P08LogY ^ 2) 5 0 q11EdgeS005G036082P08LogH6 q11EdgeS005G036082P08LogH5 q11EdgeS005G036082P08LogH6_exact hBridge32
theorem q11EdgeS005G036082P08LogH4_exact : hsum (q11EdgeS005G036082P08LogY ^ 2) 4 2 = q11EdgeS005G036082P08LogH4 := by
  have hBridge1 : q11EdgeS005G036082P08LogY = N3.frac (-29395204865) (2169628050687) := by simp only [q11EdgeS005G036082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2169628050687 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2169628050687 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4707285878327871441171969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-29395204865 : Int) * (-29395204865 : Int) * (4707285878327871441171969 : Int) = (864078069055319668225 : Int) * 2169628050687 * 2169628050687 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082P08LogY * q11EdgeS005G036082P08LogY) = N3.frac (864078069055319668225) (4707285878327871441171969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P08LogY ^ 2) = (q11EdgeS005G036082P08LogY * q11EdgeS005G036082P08LogY) := pow_two q11EdgeS005G036082P08LogY
  have hBridge8 : (q11EdgeS005G036082P08LogY ^ 2) = N3.frac (864078069055319668225) (4707285878327871441171969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082P08LogH4 = N3.frac (1918071161638077175181692) (17260048220535528617630553) := by simp only [q11EdgeS005G036082P08LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G036082P08LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G036082P08LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4707285878327871441171969 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (51780144661606585852891659 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (864078069055319668225 : Int) * (1 : Int) * (51780144661606585852891659 : Int) = (864078069055319668225 : Int) * 4707285878327871441171969 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G036082P08LogY ^ 2) * q11EdgeS005G036082P08LogH5) = N3.frac (864078069055319668225) (51780144661606585852891659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (51780144661606585852891659 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (17260048220535528617630553 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 51780144661606585852891659 + (864078069055319668225 : Int) * 9) * (17260048220535528617630553 : Int) = (1918071161638077175181692 : Int) * 9 * 51780144661606585852891659 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G036082P08LogY ^ 2) * q11EdgeS005G036082P08LogH5)) = N3.frac (1918071161638077175181692) (17260048220535528617630553) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17260048220535528617630553 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (17260048220535528617630553 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1918071161638077175181692 : Int) * 17260048220535528617630553 = (1918071161638077175181692 : Int) * 17260048220535528617630553 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G036082P08LogY ^ 2) * q11EdgeS005G036082P08LogH5)) = q11EdgeS005G036082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G036082P08LogY ^ 2) 4 1 q11EdgeS005G036082P08LogH5 q11EdgeS005G036082P08LogH4 q11EdgeS005G036082P08LogH5_exact hBridge32
theorem q11EdgeS005G036082P08LogH3_exact : hsum (q11EdgeS005G036082P08LogY ^ 2) 3 3 = q11EdgeS005G036082P08LogH3 := by
  have hBridge1 : q11EdgeS005G036082P08LogY = N3.frac (-29395204865) (2169628050687) := by simp only [q11EdgeS005G036082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2169628050687 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2169628050687 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4707285878327871441171969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-29395204865 : Int) * (-29395204865 : Int) * (4707285878327871441171969 : Int) = (864078069055319668225 : Int) * 2169628050687 * 2169628050687 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082P08LogY * q11EdgeS005G036082P08LogY) = N3.frac (864078069055319668225) (4707285878327871441171969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P08LogY ^ 2) = (q11EdgeS005G036082P08LogY * q11EdgeS005G036082P08LogY) := pow_two q11EdgeS005G036082P08LogY
  have hBridge8 : (q11EdgeS005G036082P08LogY ^ 2) = N3.frac (864078069055319668225) (4707285878327871441171969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082P08LogH3 = N3.frac (81259582790364612809440710859697670949420920525757) (568735868734495002406612787251589530170075270981999) := by simp only [q11EdgeS005G036082P08LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G036082P08LogH4 = N3.frac (1918071161638077175181692) (17260048220535528617630553) := by simp only [q11EdgeS005G036082P08LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4707285878327871441171969 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (17260048220535528617630553 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (81247981247785000343801826750227075738582181568857 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (864078069055319668225 : Int) * (1918071161638077175181692 : Int) * (81247981247785000343801826750227075738582181568857 : Int) = (1657363225658923662697729924370744405534136700 : Int) * 4707285878327871441171969 * 17260048220535528617630553 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G036082P08LogY ^ 2) * q11EdgeS005G036082P08LogH4) = N3.frac (1657363225658923662697729924370744405534136700) (81247981247785000343801826750227075738582181568857) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (81247981247785000343801826750227075738582181568857 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (568735868734495002406612787251589530170075270981999 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 81247981247785000343801826750227075738582181568857 + (1657363225658923662697729924370744405534136700 : Int) * 7) * (568735868734495002406612787251589530170075270981999 : Int) = (81259582790364612809440710859697670949420920525757 : Int) * 7 * 81247981247785000343801826750227075738582181568857 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G036082P08LogY ^ 2) * q11EdgeS005G036082P08LogH4)) = N3.frac (81259582790364612809440710859697670949420920525757) (568735868734495002406612787251589530170075270981999) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (568735868734495002406612787251589530170075270981999 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (568735868734495002406612787251589530170075270981999 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (81259582790364612809440710859697670949420920525757 : Int) * 568735868734495002406612787251589530170075270981999 = (81259582790364612809440710859697670949420920525757 : Int) * 568735868734495002406612787251589530170075270981999 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G036082P08LogY ^ 2) * q11EdgeS005G036082P08LogH4)) = q11EdgeS005G036082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G036082P08LogY ^ 2) 3 2 q11EdgeS005G036082P08LogH4 q11EdgeS005G036082P08LogH3 q11EdgeS005G036082P08LogH4_exact hBridge32
theorem q11EdgeS005G036082P08LogH2_exact : hsum (q11EdgeS005G036082P08LogY ^ 2) 2 4 = q11EdgeS005G036082P08LogH2 := by
  have hBridge1 : q11EdgeS005G036082P08LogY = N3.frac (-29395204865) (2169628050687) := by simp only [q11EdgeS005G036082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2169628050687 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2169628050687 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4707285878327871441171969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-29395204865 : Int) * (-29395204865 : Int) * (4707285878327871441171969 : Int) = (864078069055319668225 : Int) * 2169628050687 * 2169628050687 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082P08LogY * q11EdgeS005G036082P08LogY) = N3.frac (864078069055319668225) (4707285878327871441171969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P08LogY ^ 2) = (q11EdgeS005G036082P08LogY * q11EdgeS005G036082P08LogY) := pow_two q11EdgeS005G036082P08LogY
  have hBridge8 : (q11EdgeS005G036082P08LogY ^ 2) = N3.frac (864078069055319668225) (4707285878327871441171969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082P08LogH2 = N3.frac (2677553396509371000916406944122967970669869842775615367796286131315097242656) (13386011616962111526091975243501914009881590722494156194996365857330311930155) := by simp only [q11EdgeS005G036082P08LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G036082P08LogH3 = N3.frac (81259582790364612809440710859697670949420920525757) (568735868734495002406612787251589530170075270981999) := by simp only [q11EdgeS005G036082P08LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4707285878327871441171969 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (568735868734495002406612787251589530170075270981999 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2677202323392422305218395048700382801976318144498831238999273171466062386031 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (864078069055319668225 : Int) * (81259582790364612809440710859697670949420920525757 : Int) * (2677202323392422305218395048700382801976318144498831238999273171466062386031 : Int) = (70214623389739139602379084517033738710339655356825759402591969806971325 : Int) * 4707285878327871441171969 * 568735868734495002406612787251589530170075270981999 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G036082P08LogY ^ 2) * q11EdgeS005G036082P08LogH3) = N3.frac (70214623389739139602379084517033738710339655356825759402591969806971325) (2677202323392422305218395048700382801976318144498831238999273171466062386031) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2677202323392422305218395048700382801976318144498831238999273171466062386031 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (13386011616962111526091975243501914009881590722494156194996365857330311930155 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2677202323392422305218395048700382801976318144498831238999273171466062386031 + (70214623389739139602379084517033738710339655356825759402591969806971325 : Int) * 5) * (13386011616962111526091975243501914009881590722494156194996365857330311930155 : Int) = (2677553396509371000916406944122967970669869842775615367796286131315097242656 : Int) * 5 * 2677202323392422305218395048700382801976318144498831238999273171466062386031 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G036082P08LogY ^ 2) * q11EdgeS005G036082P08LogH3)) = N3.frac (2677553396509371000916406944122967970669869842775615367796286131315097242656) (13386011616962111526091975243501914009881590722494156194996365857330311930155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13386011616962111526091975243501914009881590722494156194996365857330311930155 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (13386011616962111526091975243501914009881590722494156194996365857330311930155 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2677553396509371000916406944122967970669869842775615367796286131315097242656 : Int) * 13386011616962111526091975243501914009881590722494156194996365857330311930155 = (2677553396509371000916406944122967970669869842775615367796286131315097242656 : Int) * 13386011616962111526091975243501914009881590722494156194996365857330311930155 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G036082P08LogY ^ 2) * q11EdgeS005G036082P08LogH3)) = q11EdgeS005G036082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G036082P08LogY ^ 2) 2 3 q11EdgeS005G036082P08LogH3 q11EdgeS005G036082P08LogH2 q11EdgeS005G036082P08LogH3_exact hBridge32
theorem q11EdgeS005G036082P08LogH1_exact : hsum (q11EdgeS005G036082P08LogY ^ 2) 1 5 = q11EdgeS005G036082P08LogH1 := by
  have hBridge1 : q11EdgeS005G036082P08LogY = N3.frac (-29395204865) (2169628050687) := by simp only [q11EdgeS005G036082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2169628050687 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2169628050687 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4707285878327871441171969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-29395204865 : Int) * (-29395204865 : Int) * (4707285878327871441171969 : Int) = (864078069055319668225 : Int) * 2169628050687 * 2169628050687 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082P08LogY * q11EdgeS005G036082P08LogY) = N3.frac (864078069055319668225) (4707285878327871441171969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P08LogY ^ 2) = (q11EdgeS005G036082P08LogY * q11EdgeS005G036082P08LogY) := pow_two q11EdgeS005G036082P08LogY
  have hBridge8 : (q11EdgeS005G036082P08LogY ^ 2) = N3.frac (864078069055319668225) (4707285878327871441171969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082P08LogH1 = N3.frac (4201248286477635250548876558156048250262468899927746958155221326746961862327962166623308776159016133) (12602356690331716753646374034616402692667954756700060886830864928444294628051394735345729523134365039) := by simp only [q11EdgeS005G036082P08LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G036082P08LogH2 = N3.frac (2677553396509371000916406944122967970669869842775615367796286131315097242656) (13386011616962111526091975243501914009881590722494156194996365857330311930155) := by simp only [q11EdgeS005G036082P08LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4707285878327871441171969 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (13386011616962111526091975243501914009881590722494156194996365857330311930155 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (12602356690331716753646374034616402692667954756700060886830864928444294628051394735345729523134365039 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (864078069055319668225 : Int) * (2677553396509371000916406944122967970669869842775615367796286131315097242656 : Int) * (12602356690331716753646374034616402692667954756700060886830864928444294628051394735345729523134365039 : Int) = (462723033729666000085213283914019373150647694393329211599683932196986310830588174732268447561120 : Int) * 4707285878327871441171969 * 13386011616962111526091975243501914009881590722494156194996365857330311930155 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G036082P08LogY ^ 2) * q11EdgeS005G036082P08LogH2) = N3.frac (462723033729666000085213283914019373150647694393329211599683932196986310830588174732268447561120) (12602356690331716753646374034616402692667954756700060886830864928444294628051394735345729523134365039) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (12602356690331716753646374034616402692667954756700060886830864928444294628051394735345729523134365039 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (12602356690331716753646374034616402692667954756700060886830864928444294628051394735345729523134365039 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 12602356690331716753646374034616402692667954756700060886830864928444294628051394735345729523134365039 + (462723033729666000085213283914019373150647694393329211599683932196986310830588174732268447561120 : Int) * 3) * (12602356690331716753646374034616402692667954756700060886830864928444294628051394735345729523134365039 : Int) = (4201248286477635250548876558156048250262468899927746958155221326746961862327962166623308776159016133 : Int) * 3 * 12602356690331716753646374034616402692667954756700060886830864928444294628051394735345729523134365039 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G036082P08LogY ^ 2) * q11EdgeS005G036082P08LogH2)) = N3.frac (4201248286477635250548876558156048250262468899927746958155221326746961862327962166623308776159016133) (12602356690331716753646374034616402692667954756700060886830864928444294628051394735345729523134365039) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12602356690331716753646374034616402692667954756700060886830864928444294628051394735345729523134365039 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (12602356690331716753646374034616402692667954756700060886830864928444294628051394735345729523134365039 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4201248286477635250548876558156048250262468899927746958155221326746961862327962166623308776159016133 : Int) * 12602356690331716753646374034616402692667954756700060886830864928444294628051394735345729523134365039 = (4201248286477635250548876558156048250262468899927746958155221326746961862327962166623308776159016133 : Int) * 12602356690331716753646374034616402692667954756700060886830864928444294628051394735345729523134365039 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G036082P08LogY ^ 2) * q11EdgeS005G036082P08LogH2)) = q11EdgeS005G036082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G036082P08LogY ^ 2) 1 4 q11EdgeS005G036082P08LogH2 q11EdgeS005G036082P08LogH1 q11EdgeS005G036082P08LogH2_exact hBridge32
theorem q11EdgeS005G036082P08LogH0_exact : hsum (q11EdgeS005G036082P08LogY ^ 2) 0 6 = q11EdgeS005G036082P08LogH0 := by
  have hBridge1 : q11EdgeS005G036082P08LogY = N3.frac (-29395204865) (2169628050687) := by simp only [q11EdgeS005G036082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2169628050687 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2169628050687 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4707285878327871441171969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-29395204865 : Int) * (-29395204865 : Int) * (4707285878327871441171969 : Int) = (864078069055319668225 : Int) * 2169628050687 * 2169628050687 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082P08LogY * q11EdgeS005G036082P08LogY) = N3.frac (864078069055319668225) (4707285878327871441171969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P08LogY ^ 2) = (q11EdgeS005G036082P08LogY * q11EdgeS005G036082P08LogY) := pow_two q11EdgeS005G036082P08LogY
  have hBridge8 : (q11EdgeS005G036082P08LogY ^ 2) = N3.frac (864078069055319668225) (4707285878327871441171969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082P08LogH0 = N3.frac (59326525888556263825698166313739642972892615994174596842956392302633715022969866950346298384577951307277787439060164802865716) (59322895682049262260157846916757209199919514698797393109576555531499234990310402874703906748687059117770596104320844820391791) := by simp only [q11EdgeS005G036082P08LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G036082P08LogH1 = N3.frac (4201248286477635250548876558156048250262468899927746958155221326746961862327962166623308776159016133) (12602356690331716753646374034616402692667954756700060886830864928444294628051394735345729523134365039) := by simp only [q11EdgeS005G036082P08LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4707285878327871441171969 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (12602356690331716753646374034616402692667954756700060886830864928444294628051394735345729523134365039 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (59322895682049262260157846916757209199919514698797393109576555531499234990310402874703906748687059117770596104320844820391791 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (864078069055319668225 : Int) * (4201248286477635250548876558156048250262468899927746958155221326746961862327962166623308776159016133 : Int) * (59322895682049262260157846916757209199919514698797393109576555531499234990310402874703906748687059117770596104320844820391791 : Int) = (3630206507001565540319396982433772973101295377203733379836771134480032659464075642391635890892189507191334739319982473925 : Int) * 4707285878327871441171969 * 12602356690331716753646374034616402692667954756700060886830864928444294628051394735345729523134365039 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G036082P08LogY ^ 2) * q11EdgeS005G036082P08LogH1) = N3.frac (3630206507001565540319396982433772973101295377203733379836771134480032659464075642391635890892189507191334739319982473925) (59322895682049262260157846916757209199919514698797393109576555531499234990310402874703906748687059117770596104320844820391791) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (59322895682049262260157846916757209199919514698797393109576555531499234990310402874703906748687059117770596104320844820391791 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (59322895682049262260157846916757209199919514698797393109576555531499234990310402874703906748687059117770596104320844820391791 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 59322895682049262260157846916757209199919514698797393109576555531499234990310402874703906748687059117770596104320844820391791 + (3630206507001565540319396982433772973101295377203733379836771134480032659464075642391635890892189507191334739319982473925 : Int) * 1) * (59322895682049262260157846916757209199919514698797393109576555531499234990310402874703906748687059117770596104320844820391791 : Int) = (59326525888556263825698166313739642972892615994174596842956392302633715022969866950346298384577951307277787439060164802865716 : Int) * 1 * 59322895682049262260157846916757209199919514698797393109576555531499234990310402874703906748687059117770596104320844820391791 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G036082P08LogY ^ 2) * q11EdgeS005G036082P08LogH1)) = N3.frac (59326525888556263825698166313739642972892615994174596842956392302633715022969866950346298384577951307277787439060164802865716) (59322895682049262260157846916757209199919514698797393109576555531499234990310402874703906748687059117770596104320844820391791) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (59322895682049262260157846916757209199919514698797393109576555531499234990310402874703906748687059117770596104320844820391791 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (59322895682049262260157846916757209199919514698797393109576555531499234990310402874703906748687059117770596104320844820391791 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (59326525888556263825698166313739642972892615994174596842956392302633715022969866950346298384577951307277787439060164802865716 : Int) * 59322895682049262260157846916757209199919514698797393109576555531499234990310402874703906748687059117770596104320844820391791 = (59326525888556263825698166313739642972892615994174596842956392302633715022969866950346298384577951307277787439060164802865716 : Int) * 59322895682049262260157846916757209199919514698797393109576555531499234990310402874703906748687059117770596104320844820391791 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G036082P08LogY ^ 2) * q11EdgeS005G036082P08LogH1)) = q11EdgeS005G036082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G036082P08LogY ^ 2) 0 5 q11EdgeS005G036082P08LogH1 q11EdgeS005G036082P08LogH0 q11EdgeS005G036082P08LogH1_exact hBridge32
theorem q11EdgeS005G036082P08LogP0_exact : (q11EdgeS005G036082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G036082P08LogP0 := by
  have hBridge1 : q11EdgeS005G036082P08LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G036082P08LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G036082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G036082P08LogP1_exact : (q11EdgeS005G036082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G036082P08LogP1 := by
  have hBridge1 : q11EdgeS005G036082P08LogP1 = N3.frac (864078069055319668225) (4707285878327871441171969) := by simp only [q11EdgeS005G036082P08LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082P08LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G036082P08LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082P08LogY = N3.frac (-29395204865) (2169628050687) := by simp only [q11EdgeS005G036082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2169628050687 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2169628050687 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4707285878327871441171969 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-29395204865 : Int) * (-29395204865 : Int) * (4707285878327871441171969 : Int) = (864078069055319668225 : Int) * 2169628050687 * 2169628050687 := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082P08LogY * q11EdgeS005G036082P08LogY) = N3.frac (864078069055319668225) (4707285878327871441171969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P08LogY ^ 2) = (q11EdgeS005G036082P08LogY * q11EdgeS005G036082P08LogY) := pow_two q11EdgeS005G036082P08LogY
  have hBridge10 : (q11EdgeS005G036082P08LogY ^ 2) = N3.frac (864078069055319668225) (4707285878327871441171969) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4707285878327871441171969 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4707285878327871441171969 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (864078069055319668225 : Int) * (4707285878327871441171969 : Int) = (864078069055319668225 : Int) * 1 * 4707285878327871441171969 := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082P08LogP0 * (q11EdgeS005G036082P08LogY ^ 2)) = N3.frac (864078069055319668225) (4707285878327871441171969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4707285878327871441171969 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4707285878327871441171969 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (864078069055319668225 : Int) * 4707285878327871441171969 = (864078069055319668225 : Int) * 4707285878327871441171969 := by decide +kernel
  have hBridge19 : (q11EdgeS005G036082P08LogP0 * (q11EdgeS005G036082P08LogY ^ 2)) = q11EdgeS005G036082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P08LogY ^ 2) 0 q11EdgeS005G036082P08LogP0 q11EdgeS005G036082P08LogP1 q11EdgeS005G036082P08LogP0_exact hBridge19
theorem q11EdgeS005G036082P08LogP2_exact : (q11EdgeS005G036082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G036082P08LogP2 := by
  have hBridge1 : q11EdgeS005G036082P08LogP2 = N3.frac (746630909422369785198217580742524074650625) (22158540340305000093764134568243747928704231336961) := by simp only [q11EdgeS005G036082P08LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082P08LogP1 = N3.frac (864078069055319668225) (4707285878327871441171969) := by simp only [q11EdgeS005G036082P08LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082P08LogY = N3.frac (-29395204865) (2169628050687) := by simp only [q11EdgeS005G036082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2169628050687 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2169628050687 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4707285878327871441171969 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-29395204865 : Int) * (-29395204865 : Int) * (4707285878327871441171969 : Int) = (864078069055319668225 : Int) * 2169628050687 * 2169628050687 := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082P08LogY * q11EdgeS005G036082P08LogY) = N3.frac (864078069055319668225) (4707285878327871441171969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P08LogY ^ 2) = (q11EdgeS005G036082P08LogY * q11EdgeS005G036082P08LogY) := pow_two q11EdgeS005G036082P08LogY
  have hBridge10 : (q11EdgeS005G036082P08LogY ^ 2) = N3.frac (864078069055319668225) (4707285878327871441171969) := hBridge9.trans hBridge8
  have hInt11 : (4707285878327871441171969 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4707285878327871441171969 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (22158540340305000093764134568243747928704231336961 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (864078069055319668225 : Int) * (864078069055319668225 : Int) * (22158540340305000093764134568243747928704231336961 : Int) = (746630909422369785198217580742524074650625 : Int) * 4707285878327871441171969 * 4707285878327871441171969 := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082P08LogP1 * (q11EdgeS005G036082P08LogY ^ 2)) = N3.frac (746630909422369785198217580742524074650625) (22158540340305000093764134568243747928704231336961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22158540340305000093764134568243747928704231336961 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (22158540340305000093764134568243747928704231336961 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (746630909422369785198217580742524074650625 : Int) * 22158540340305000093764134568243747928704231336961 = (746630909422369785198217580742524074650625 : Int) * 22158540340305000093764134568243747928704231336961 := by decide +kernel
  have hBridge19 : (q11EdgeS005G036082P08LogP1 * (q11EdgeS005G036082P08LogY ^ 2)) = q11EdgeS005G036082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P08LogY ^ 2) 1 q11EdgeS005G036082P08LogP1 q11EdgeS005G036082P08LogP2 q11EdgeS005G036082P08LogP1_exact hBridge19
theorem q11EdgeS005G036082P08LogP3_exact : (q11EdgeS005G036082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G036082P08LogP3 := by
  have hBridge1 : q11EdgeS005G036082P08LogP3 = N3.frac (645147394510698563593796152320281701038162480601872707788890625) (104306584028276193709807599300014914362713693941512905415556097589586846209) := by simp only [q11EdgeS005G036082P08LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082P08LogP2 = N3.frac (746630909422369785198217580742524074650625) (22158540340305000093764134568243747928704231336961) := by simp only [q11EdgeS005G036082P08LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082P08LogY = N3.frac (-29395204865) (2169628050687) := by simp only [q11EdgeS005G036082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2169628050687 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2169628050687 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4707285878327871441171969 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-29395204865 : Int) * (-29395204865 : Int) * (4707285878327871441171969 : Int) = (864078069055319668225 : Int) * 2169628050687 * 2169628050687 := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082P08LogY * q11EdgeS005G036082P08LogY) = N3.frac (864078069055319668225) (4707285878327871441171969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P08LogY ^ 2) = (q11EdgeS005G036082P08LogY * q11EdgeS005G036082P08LogY) := pow_two q11EdgeS005G036082P08LogY
  have hBridge10 : (q11EdgeS005G036082P08LogY ^ 2) = N3.frac (864078069055319668225) (4707285878327871441171969) := hBridge9.trans hBridge8
  have hInt11 : (22158540340305000093764134568243747928704231336961 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4707285878327871441171969 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (104306584028276193709807599300014914362713693941512905415556097589586846209 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (746630909422369785198217580742524074650625 : Int) * (864078069055319668225 : Int) * (104306584028276193709807599300014914362713693941512905415556097589586846209 : Int) = (645147394510698563593796152320281701038162480601872707788890625 : Int) * 22158540340305000093764134568243747928704231336961 * 4707285878327871441171969 := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082P08LogP2 * (q11EdgeS005G036082P08LogY ^ 2)) = N3.frac (645147394510698563593796152320281701038162480601872707788890625) (104306584028276193709807599300014914362713693941512905415556097589586846209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (104306584028276193709807599300014914362713693941512905415556097589586846209 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (104306584028276193709807599300014914362713693941512905415556097589586846209 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (645147394510698563593796152320281701038162480601872707788890625 : Int) * 104306584028276193709807599300014914362713693941512905415556097589586846209 = (645147394510698563593796152320281701038162480601872707788890625 : Int) * 104306584028276193709807599300014914362713693941512905415556097589586846209 := by decide +kernel
  have hBridge19 : (q11EdgeS005G036082P08LogP2 * (q11EdgeS005G036082P08LogY ^ 2)) = q11EdgeS005G036082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P08LogY ^ 2) 2 q11EdgeS005G036082P08LogP2 q11EdgeS005G036082P08LogP3 q11EdgeS005G036082P08LogP2_exact hBridge19
theorem q11EdgeS005G036082P08LogP4_exact : (q11EdgeS005G036082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G036082P08LogP4 := by
  have hBridge1 : q11EdgeS005G036082P08LogP4 = N3.frac (557457714904874954491756110427531748583730279186685913620564467410766927715812890625) (491000910012924029362845741608431273740309925585716657928475256952375115378625768909573877524715521) := by simp only [q11EdgeS005G036082P08LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082P08LogP3 = N3.frac (645147394510698563593796152320281701038162480601872707788890625) (104306584028276193709807599300014914362713693941512905415556097589586846209) := by simp only [q11EdgeS005G036082P08LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082P08LogY = N3.frac (-29395204865) (2169628050687) := by simp only [q11EdgeS005G036082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2169628050687 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2169628050687 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4707285878327871441171969 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-29395204865 : Int) * (-29395204865 : Int) * (4707285878327871441171969 : Int) = (864078069055319668225 : Int) * 2169628050687 * 2169628050687 := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082P08LogY * q11EdgeS005G036082P08LogY) = N3.frac (864078069055319668225) (4707285878327871441171969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P08LogY ^ 2) = (q11EdgeS005G036082P08LogY * q11EdgeS005G036082P08LogY) := pow_two q11EdgeS005G036082P08LogY
  have hBridge10 : (q11EdgeS005G036082P08LogY ^ 2) = N3.frac (864078069055319668225) (4707285878327871441171969) := hBridge9.trans hBridge8
  have hInt11 : (104306584028276193709807599300014914362713693941512905415556097589586846209 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4707285878327871441171969 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (491000910012924029362845741608431273740309925585716657928475256952375115378625768909573877524715521 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (645147394510698563593796152320281701038162480601872707788890625 : Int) * (864078069055319668225 : Int) * (491000910012924029362845741608431273740309925585716657928475256952375115378625768909573877524715521 : Int) = (557457714904874954491756110427531748583730279186685913620564467410766927715812890625 : Int) * 104306584028276193709807599300014914362713693941512905415556097589586846209 * 4707285878327871441171969 := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082P08LogP3 * (q11EdgeS005G036082P08LogY ^ 2)) = N3.frac (557457714904874954491756110427531748583730279186685913620564467410766927715812890625) (491000910012924029362845741608431273740309925585716657928475256952375115378625768909573877524715521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (491000910012924029362845741608431273740309925585716657928475256952375115378625768909573877524715521 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (491000910012924029362845741608431273740309925585716657928475256952375115378625768909573877524715521 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (557457714904874954491756110427531748583730279186685913620564467410766927715812890625 : Int) * 491000910012924029362845741608431273740309925585716657928475256952375115378625768909573877524715521 = (557457714904874954491756110427531748583730279186685913620564467410766927715812890625 : Int) * 491000910012924029362845741608431273740309925585716657928475256952375115378625768909573877524715521 := by decide +kernel
  have hBridge19 : (q11EdgeS005G036082P08LogP3 * (q11EdgeS005G036082P08LogY ^ 2)) = q11EdgeS005G036082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P08LogY ^ 2) 3 q11EdgeS005G036082P08LogP3 q11EdgeS005G036082P08LogP4 q11EdgeS005G036082P08LogP3_exact hBridge19
theorem q11EdgeS005G036082P08LogP5_exact : (q11EdgeS005G036082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G036082P08LogP5 := by
  have hBridge1 : q11EdgeS005G036082P08LogP5 = N3.frac (481686985874995245201703816234768319278890663693768527428252231269079551584129634530599529320553212890625) (2311281649949971256889266762990540618178682390862236095178307358370100064557548163949502860338456848744308939129383564430849) := by simp only [q11EdgeS005G036082P08LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082P08LogP4 = N3.frac (557457714904874954491756110427531748583730279186685913620564467410766927715812890625) (491000910012924029362845741608431273740309925585716657928475256952375115378625768909573877524715521) := by simp only [q11EdgeS005G036082P08LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082P08LogY = N3.frac (-29395204865) (2169628050687) := by simp only [q11EdgeS005G036082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2169628050687 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2169628050687 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4707285878327871441171969 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-29395204865 : Int) * (-29395204865 : Int) * (4707285878327871441171969 : Int) = (864078069055319668225 : Int) * 2169628050687 * 2169628050687 := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082P08LogY * q11EdgeS005G036082P08LogY) = N3.frac (864078069055319668225) (4707285878327871441171969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P08LogY ^ 2) = (q11EdgeS005G036082P08LogY * q11EdgeS005G036082P08LogY) := pow_two q11EdgeS005G036082P08LogY
  have hBridge10 : (q11EdgeS005G036082P08LogY ^ 2) = N3.frac (864078069055319668225) (4707285878327871441171969) := hBridge9.trans hBridge8
  have hInt11 : (491000910012924029362845741608431273740309925585716657928475256952375115378625768909573877524715521 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4707285878327871441171969 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2311281649949971256889266762990540618178682390862236095178307358370100064557548163949502860338456848744308939129383564430849 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (557457714904874954491756110427531748583730279186685913620564467410766927715812890625 : Int) * (864078069055319668225 : Int) * (2311281649949971256889266762990540618178682390862236095178307358370100064557548163949502860338456848744308939129383564430849 : Int) = (481686985874995245201703816234768319278890663693768527428252231269079551584129634530599529320553212890625 : Int) * 491000910012924029362845741608431273740309925585716657928475256952375115378625768909573877524715521 * 4707285878327871441171969 := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082P08LogP4 * (q11EdgeS005G036082P08LogY ^ 2)) = N3.frac (481686985874995245201703816234768319278890663693768527428252231269079551584129634530599529320553212890625) (2311281649949971256889266762990540618178682390862236095178307358370100064557548163949502860338456848744308939129383564430849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2311281649949971256889266762990540618178682390862236095178307358370100064557548163949502860338456848744308939129383564430849 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2311281649949971256889266762990540618178682390862236095178307358370100064557548163949502860338456848744308939129383564430849 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (481686985874995245201703816234768319278890663693768527428252231269079551584129634530599529320553212890625 : Int) * 2311281649949971256889266762990540618178682390862236095178307358370100064557548163949502860338456848744308939129383564430849 = (481686985874995245201703816234768319278890663693768527428252231269079551584129634530599529320553212890625 : Int) * 2311281649949971256889266762990540618178682390862236095178307358370100064557548163949502860338456848744308939129383564430849 := by decide +kernel
  have hBridge19 : (q11EdgeS005G036082P08LogP4 * (q11EdgeS005G036082P08LogY ^ 2)) = q11EdgeS005G036082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P08LogY ^ 2) 4 q11EdgeS005G036082P08LogP4 q11EdgeS005G036082P08LogP5 q11EdgeS005G036082P08LogP4_exact hBridge19
theorem q11EdgeS005G036082P08LogP6_exact : (q11EdgeS005G036082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G036082P08LogP6 := by
  have hBridge1 : q11EdgeS005G036082P08LogP6 = N3.frac (416215160643942931104974747330080238303703069278889019274767051977205404265622077145641987265235771778631321613692168212890625) (10879863471647842349584179091165256577629006036969075884875606533081569795920061248056547601534748978665491154136568565933880943915221768675017671681) := by simp only [q11EdgeS005G036082P08LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082P08LogP5 = N3.frac (481686985874995245201703816234768319278890663693768527428252231269079551584129634530599529320553212890625) (2311281649949971256889266762990540618178682390862236095178307358370100064557548163949502860338456848744308939129383564430849) := by simp only [q11EdgeS005G036082P08LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082P08LogY = N3.frac (-29395204865) (2169628050687) := by simp only [q11EdgeS005G036082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2169628050687 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2169628050687 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4707285878327871441171969 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-29395204865 : Int) * (-29395204865 : Int) * (4707285878327871441171969 : Int) = (864078069055319668225 : Int) * 2169628050687 * 2169628050687 := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082P08LogY * q11EdgeS005G036082P08LogY) = N3.frac (864078069055319668225) (4707285878327871441171969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P08LogY ^ 2) = (q11EdgeS005G036082P08LogY * q11EdgeS005G036082P08LogY) := pow_two q11EdgeS005G036082P08LogY
  have hBridge10 : (q11EdgeS005G036082P08LogY ^ 2) = N3.frac (864078069055319668225) (4707285878327871441171969) := hBridge9.trans hBridge8
  have hInt11 : (2311281649949971256889266762990540618178682390862236095178307358370100064557548163949502860338456848744308939129383564430849 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4707285878327871441171969 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (10879863471647842349584179091165256577629006036969075884875606533081569795920061248056547601534748978665491154136568565933880943915221768675017671681 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (481686985874995245201703816234768319278890663693768527428252231269079551584129634530599529320553212890625 : Int) * (864078069055319668225 : Int) * (10879863471647842349584179091165256577629006036969075884875606533081569795920061248056547601534748978665491154136568565933880943915221768675017671681 : Int) = (416215160643942931104974747330080238303703069278889019274767051977205404265622077145641987265235771778631321613692168212890625 : Int) * 2311281649949971256889266762990540618178682390862236095178307358370100064557548163949502860338456848744308939129383564430849 * 4707285878327871441171969 := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082P08LogP5 * (q11EdgeS005G036082P08LogY ^ 2)) = N3.frac (416215160643942931104974747330080238303703069278889019274767051977205404265622077145641987265235771778631321613692168212890625) (10879863471647842349584179091165256577629006036969075884875606533081569795920061248056547601534748978665491154136568565933880943915221768675017671681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10879863471647842349584179091165256577629006036969075884875606533081569795920061248056547601534748978665491154136568565933880943915221768675017671681 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (10879863471647842349584179091165256577629006036969075884875606533081569795920061248056547601534748978665491154136568565933880943915221768675017671681 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (416215160643942931104974747330080238303703069278889019274767051977205404265622077145641987265235771778631321613692168212890625 : Int) * 10879863471647842349584179091165256577629006036969075884875606533081569795920061248056547601534748978665491154136568565933880943915221768675017671681 = (416215160643942931104974747330080238303703069278889019274767051977205404265622077145641987265235771778631321613692168212890625 : Int) * 10879863471647842349584179091165256577629006036969075884875606533081569795920061248056547601534748978665491154136568565933880943915221768675017671681 := by decide +kernel
  have hBridge19 : (q11EdgeS005G036082P08LogP5 * (q11EdgeS005G036082P08LogY ^ 2)) = q11EdgeS005G036082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P08LogY ^ 2) 5 q11EdgeS005G036082P08LogP5 q11EdgeS005G036082P08LogP6 q11EdgeS005G036082P08LogP5_exact hBridge19
def q11EdgeS005G036082P08LogPositive : QI := ⟨((91541011977 : Rat) / 137438953472), ((366164047909 : Rat) / 549755813888)⟩
theorem q11EdgeS005G036082P08LogPositive_exact : logPos q11EdgeS005G036082P08LogArgument q11EdgeS005G036082P08LogK = q11EdgeS005G036082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G036082P08LogArgument q11EdgeS005G036082P08LogK q11EdgeS005G036082P08LogDown q11EdgeS005G036082P08LogUp q11EdgeS005G036082P08LogY q11EdgeS005G036082P08LogH0 q11EdgeS005G036082P08LogP6 q11EdgeS005G036082P08LogPositive
    q11EdgeS005G036082P08LogDown_exact q11EdgeS005G036082P08LogUp_exact q11EdgeS005G036082P08LogY_exact q11EdgeS005G036082P08LogH0_exact q11EdgeS005G036082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082P08LogDown = N3.frac (1070116422911) (1099511627776) := by simp only [q11EdgeS005G036082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G036082P08LogUp = N3.frac (4180142277) (4294967296) := by simp only [q11EdgeS005G036082P08LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G036082P08LogY = N3.frac (-29395204865) (2169628050687) := by simp only [q11EdgeS005G036082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G036082P08LogH0 = N3.frac (59326525888556263825698166313739642972892615994174596842956392302633715022969866950346298384577951307277787439060164802865716) (59322895682049262260157846916757209199919514698797393109576555531499234990310402874703906748687059117770596104320844820391791) := by simp only [q11EdgeS005G036082P08LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G036082P08LogP6 = N3.frac (416215160643942931104974747330080238303703069278889019274767051977205404265622077145641987265235771778631321613692168212890625) (10879863471647842349584179091165256577629006036969075884875606533081569795920061248056547601534748978665491154136568565933880943915221768675017671681) := by simp only [q11EdgeS005G036082P08LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1070116422911 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G036082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2169628050687 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-29395204865 : Int) * 1 < (0 : Int) * 2169628050687 := by decide +kernel
  have hBridge16 : q11EdgeS005G036082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G036082P08LogY) = N3.frac (29395204865) (2169628050687) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-29395204865) (2169628050687))
  have hInt18 : (2169628050687 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (59322895682049262260157846916757209199919514698797393109576555531499234990310402874703906748687059117770596104320844820391791 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (128708618519752790215012705270930896951675639553242831955487827569802492438658902722101478301457328070271348387063630645687662134946710417 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-29395204865 : Int) * (59326525888556263825698166313739642972892615994174596842956392302633715022969866950346298384577951307277787439060164802865716 : Int) * (128708618519752790215012705270930896951675639553242831955487827569802492438658902722101478301457328070271348387063630645687662134946710417 : Int) = (-1743915382422837534235386250447218669460136088794537920777485383997227132156227419727222223709087435239425127235097247440900060904908340 : Int) * 2169628050687 * 59322895682049262260157846916757209199919514698797393109576555531499234990310402874703906748687059117770596104320844820391791 := by decide +kernel
  have hBridge22 : (q11EdgeS005G036082P08LogY * q11EdgeS005G036082P08LogH0) = N3.frac (-1743915382422837534235386250447218669460136088794537920777485383997227132156227419727222223709087435239425127235097247440900060904908340) (128708618519752790215012705270930896951675639553242831955487827569802492438658902722101478301457328070271348387063630645687662134946710417) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (128708618519752790215012705270930896951675639553242831955487827569802492438658902722101478301457328070271348387063630645687662134946710417 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (128708618519752790215012705270930896951675639553242831955487827569802492438658902722101478301457328070271348387063630645687662134946710417 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-1743915382422837534235386250447218669460136088794537920777485383997227132156227419727222223709087435239425127235097247440900060904908340 : Int) * (128708618519752790215012705270930896951675639553242831955487827569802492438658902722101478301457328070271348387063630645687662134946710417 : Int) = (-3487830764845675068470772500894437338920272177589075841554970767994454264312454839454444447418174870478850254470194494881800121809816680 : Int) * 1 * 128708618519752790215012705270930896951675639553242831955487827569802492438658902722101478301457328070271348387063630645687662134946710417 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G036082P08LogY * q11EdgeS005G036082P08LogH0)) = N3.frac (-3487830764845675068470772500894437338920272177589075841554970767994454264312454839454444447418174870478850254470194494881800121809816680) (128708618519752790215012705270930896951675639553242831955487827569802492438658902722101478301457328070271348387063630645687662134946710417) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2169628050687 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (10879863471647842349584179091165256577629006036969075884875606533081569795920061248056547601534748978665491154136568565933880943915221768675017671681 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (23605256975732004688657808486579978891901425260258571169802441827846568455487978891298575739864862636075873723384765114290245146075518179757687029804525392494847 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (29395204865 : Int) * (416215160643942931104974747330080238303703069278889019274767051977205404265622077145641987265235771778631321613692168212890625 : Int) * (23605256975732004688657808486579978891901425260258571169802441827846568455487978891298575739864862636075873723384765114290245146075518179757687029804525392494847 : Int) = (12234729915047587781199313518419320381825371809582230541180711218022056168573105834362980657607326603959253128140183673663960855712890625 : Int) * 2169628050687 * 10879863471647842349584179091165256577629006036969075884875606533081569795920061248056547601534748978665491154136568565933880943915221768675017671681 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G036082P08LogY) * q11EdgeS005G036082P08LogP6) = N3.frac (12234729915047587781199313518419320381825371809582230541180711218022056168573105834362980657607326603959253128140183673663960855712890625) (23605256975732004688657808486579978891901425260258571169802441827846568455487978891298575739864862636075873723384765114290245146075518179757687029804525392494847) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2169628050687 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2169628050687 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4707285878327871441171969 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-29395204865 : Int) * (-29395204865 : Int) * (4707285878327871441171969 : Int) = (864078069055319668225 : Int) * 2169628050687 * 2169628050687 := by decide +kernel
  have hBridge37 : (q11EdgeS005G036082P08LogY * q11EdgeS005G036082P08LogY) = N3.frac (864078069055319668225) (4707285878327871441171969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G036082P08LogY ^ 2) = (q11EdgeS005G036082P08LogY * q11EdgeS005G036082P08LogY) := pow_two q11EdgeS005G036082P08LogY
  have hBridge39 : (q11EdgeS005G036082P08LogY ^ 2) = N3.frac (864078069055319668225) (4707285878327871441171969) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4707285878327871441171969 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4707285878327871441171969 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4707285878327871441171969 - (864078069055319668225 : Int) * 1) * (4707285878327871441171969 : Int) = (4706421800258816121503744 : Int) * 1 * 4707285878327871441171969 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G036082P08LogY ^ 2)) = N3.frac (4706421800258816121503744) (4707285878327871441171969) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (23605256975732004688657808486579978891901425260258571169802441827846568455487978891298575739864862636075873723384765114290245146075518179757687029804525392494847 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4707285878327871441171969 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (23600923951268576412785059353275640530062197098743151386068853925378276627632122879576851442306864018501356390179187350769714596703934833460882950896551746076672 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4706421800258816121503744 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (12234729915047587781199313518419320381825371809582230541180711218022056168573105834362980657607326603959253128140183673663960855712890625 : Int) * 4707285878327871441171969 * (23600923951268576412785059353275640530062197098743151386068853925378276627632122879576851442306864018501356390179187350769714596703934833460882950896551746076672 : Int) = (12234729915047587781199313518419320381825371809582230541180711218022056168573105834362980657607326603959253128140183673663960855712890625 : Int) * 23605256975732004688657808486579978891901425260258571169802441827846568455487978891298575739864862636075873723384765114290245146075518179757687029804525392494847 * (4706421800258816121503744 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G036082P08LogY) * q11EdgeS005G036082P08LogP6) / ((1 : Rat) - (q11EdgeS005G036082P08LogY ^ 2))) = N3.frac (12234729915047587781199313518419320381825371809582230541180711218022056168573105834362980657607326603959253128140183673663960855712890625) (23600923951268576412785059353275640530062197098743151386068853925378276627632122879576851442306864018501356390179187350769714596703934833460882950896551746076672) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (23600923951268576412785059353275640530062197098743151386068853925378276627632122879576851442306864018501356390179187350769714596703934833460882950896551746076672 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (11800461975634288206392529676637820265031098549371575693034426962689138313816061439788425721153432009250678195089593675384857298351967416730441475448275873038336 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (12234729915047587781199313518419320381825371809582230541180711218022056168573105834362980657607326603959253128140183673663960855712890625 : Int) * (11800461975634288206392529676637820265031098549371575693034426962689138313816061439788425721153432009250678195089593675384857298351967416730441475448275873038336 : Int) = (12234729915047587781199313518419320381825371809582230541180711218022056168573105834362980657607326603959253128140183673663960855712890625 : Int) * 1 * 23600923951268576412785059353275640530062197098743151386068853925378276627632122879576851442306864018501356390179187350769714596703934833460882950896551746076672 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G036082P08LogY) * q11EdgeS005G036082P08LogP6) / ((1 : Rat) - (q11EdgeS005G036082P08LogY ^ 2)))) = N3.frac (12234729915047587781199313518419320381825371809582230541180711218022056168573105834362980657607326603959253128140183673663960855712890625) (11800461975634288206392529676637820265031098549371575693034426962689138313816061439788425721153432009250678195089593675384857298351967416730441475448275873038336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G036082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G036082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G036082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G036082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (4294967296 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((4180142277 : Int) * 1099511627776 - (1070116422911 : Int) * 4294967296) * (1099511627776 : Int) = (1 : Int) * 4294967296 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G036082P08LogUp - q11EdgeS005G036082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1070116422911 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1070116422911 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (1070116422911 : Int) = (1 : Int) * 1099511627776 * (1070116422911 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G036082P08LogUp - q11EdgeS005G036082P08LogDown) / q11EdgeS005G036082P08LogDown) = N3.frac (1) (1070116422911) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (128708618519752790215012705270930896951675639553242831955487827569802492438658902722101478301457328070271348387063630645687662134946710417 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (11800461975634288206392529676637820265031098549371575693034426962689138313816061439788425721153432009250678195089593675384857298351967416730441475448275873038336 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (908635572123840191892224785101112160407394588301611328363650876127063650163836730863708780528814264712302221021898713004634011973101491088243993609517242223951872 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-3487830764845675068470772500894437338920272177589075841554970767994454264312454839454444447418174870478850254470194494881800121809816680 : Int) * 11800461975634288206392529676637820265031098549371575693034426962689138313816061439788425721153432009250678195089593675384857298351967416730441475448275873038336 - (12234729915047587781199313518419320381825371809582230541180711218022056168573105834362980657607326603959253128140183673663960855712890625 : Int) * 128708618519752790215012705270930896951675639553242831955487827569802492438658902722101478301457328070271348387063630645687662134946710417) * (908635572123840191892224785101112160407394588301611328363650876127063650163836730863708780528814264712302221021898713004634011973101491088243993609517242223951872 : Int) = (-24622804120924598413480138524260259473571750692790177185678213028577349919499794311780418873337393497205352087267593771610548525086475084257130785085383753053005 : Int) * 128708618519752790215012705270930896951675639553242831955487827569802492438658902722101478301457328070271348387063630645687662134946710417 * 11800461975634288206392529676637820265031098549371575693034426962689138313816061439788425721153432009250678195089593675384857298351967416730441475448275873038336 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G036082P08LogY * q11EdgeS005G036082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G036082P08LogY) * q11EdgeS005G036082P08LogP6) / ((1 : Rat) - (q11EdgeS005G036082P08LogY ^ 2))))) = N3.frac (-24622804120924598413480138524260259473571750692790177185678213028577349919499794311780418873337393497205352087267593771610548525086475084257130785085383753053005) (908635572123840191892224785101112160407394588301611328363650876127063650163836730863708780528814264712302221021898713004634011973101491088243993609517242223951872) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G036082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (908635572123840191892224785101112160407394588301611328363650876127063650163836730863708780528814264712302221021898713004634011973101491088243993609517242223951872 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (433271204053802581735718147802883224681565565253072418386292875350505662042539945060591116203696377140189276228856426718060499178457971138116833500631924736000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-24622804120924598413480138524260259473571750692790177185678213028577349919499794311780418873337393497205352087267593771610548525086475084257130785085383753053005 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 908635572123840191892224785101112160407394588301611328363650876127063650163836730863708780528814264712302221021898713004634011973101491088243993609517242223951872) * (433271204053802581735718147802883224681565565253072418386292875350505662042539945060591116203696377140189276228856426718060499178457971138116833500631924736000000000000000000000 : Int) = (288579645563692125295377183573739104932060260594307233832834954282609471798325523312311786507987160492557092695356192126133079811272112324941025565071279959072621538929094398287 : Int) * 908635572123840191892224785101112160407394588301611328363650876127063650163836730863708780528814264712302221021898713004634011973101491088243993609517242223951872 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G036082P08LogY * q11EdgeS005G036082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G036082P08LogY) * q11EdgeS005G036082P08LogP6) / ((1 : Rat) - (q11EdgeS005G036082P08LogY ^ 2))))) + ((q11EdgeS005G036082P08LogK : Rat) * L2.lo)) = N3.frac (288579645563692125295377183573739104932060260594307233832834954282609471798325523312311786507987160492557092695356192126133079811272112324941025565071279959072621538929094398287) (433271204053802581735718147802883224681565565253072418386292875350505662042539945060591116203696377140189276228856426718060499178457971138116833500631924736000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (128708618519752790215012705270930896951675639553242831955487827569802492438658902722101478301457328070271348387063630645687662134946710417 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (11800461975634288206392529676637820265031098549371575693034426962689138313816061439788425721153432009250678195089593675384857298351967416730441475448275873038336 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (908635572123840191892224785101112160407394588301611328363650876127063650163836730863708780528814264712302221021898713004634011973101491088243993609517242223951872 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-3487830764845675068470772500894437338920272177589075841554970767994454264312454839454444447418174870478850254470194494881800121809816680 : Int) * 11800461975634288206392529676637820265031098549371575693034426962689138313816061439788425721153432009250678195089593675384857298351967416730441475448275873038336 + (12234729915047587781199313518419320381825371809582230541180711218022056168573105834362980657607326603959253128140183673663960855712890625 : Int) * 128708618519752790215012705270930896951675639553242831955487827569802492438658902722101478301457328070271348387063630645687662134946710417) * (908635572123840191892224785101112160407394588301611328363650876127063650163836730863708780528814264712302221021898713004634011973101491088243993609517242223951872 : Int) = (-24622804120924598413478254375853342145053445998508340610339411921318674255996452482252843476687433238906860188246322243313538800104741495971386535113603967896755 : Int) * 128708618519752790215012705270930896951675639553242831955487827569802492438658902722101478301457328070271348387063630645687662134946710417 * 11800461975634288206392529676637820265031098549371575693034426962689138313816061439788425721153432009250678195089593675384857298351967416730441475448275873038336 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G036082P08LogY * q11EdgeS005G036082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G036082P08LogY) * q11EdgeS005G036082P08LogP6) / ((1 : Rat) - (q11EdgeS005G036082P08LogY ^ 2))))) = N3.frac (-24622804120924598413478254375853342145053445998508340610339411921318674255996452482252843476687433238906860188246322243313538800104741495971386535113603967896755) (908635572123840191892224785101112160407394588301611328363650876127063650163836730863708780528814264712302221021898713004634011973101491088243993609517242223951872) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (908635572123840191892224785101112160407394588301611328363650876127063650163836730863708780528814264712302221021898713004634011973101491088243993609517242223951872 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1070116422911 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (908635572123840191892224785101112160407394588301611328363650876127063650163836730863708780528814264712302221021898713004634011973101491088243993609517242223951872 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-24622804120924598413478254375853342145053445998508340610339411921318674255996452482252843476687433238906860188246322243313538800104741495971386535113603967896755 : Int) * 1070116422911 + (1 : Int) * 908635572123840191892224785101112160407394588301611328363650876127063650163836730863708780528814264712302221021898713004634011973101491088243993609517242223951872) * (908635572123840191892224785101112160407394588301611328363650876127063650163836730863708780528814264712302221021898713004634011973101491088243993609517242223951872 : Int) = (-24622804120075498677533532715982783357423670604895449017203700667821979553191887189908532784912962236234712445729036000239090452311970620118135473439930973441203 : Int) * 908635572123840191892224785101112160407394588301611328363650876127063650163836730863708780528814264712302221021898713004634011973101491088243993609517242223951872 * 1070116422911 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G036082P08LogY * q11EdgeS005G036082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G036082P08LogY) * q11EdgeS005G036082P08LogP6) / ((1 : Rat) - (q11EdgeS005G036082P08LogY ^ 2))))) + ((q11EdgeS005G036082P08LogUp - q11EdgeS005G036082P08LogDown) / q11EdgeS005G036082P08LogDown)) = N3.frac (-24622804120075498677533532715982783357423670604895449017203700667821979553191887189908532784912962236234712445729036000239090452311970620118135473439930973441203) (908635572123840191892224785101112160407394588301611328363650876127063650163836730863708780528814264712302221021898713004634011973101491088243993609517242223951872) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G036082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (908635572123840191892224785101112160407394588301611328363650876127063650163836730863708780528814264712302221021898713004634011973101491088243993609517242223951872 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (433271204053802581735718147802883224681565565253072418386292875350505662042539945060591116203696377140189276228856426718060499178457971138116833500631924736000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-24622804120075498677533532715982783357423670604895449017203700667821979553191887189908532784912962236234712445729036000239090452311970620118135473439930973441203 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 908635572123840191892224785101112160407394588301611328363650876127063650163836730863708780528814264712302221021898713004634011973101491088243993609517242223951872) * (433271204053802581735718147802883224681565565253072418386292875350505662042539945060591116203696377140189276228856426718060499178457971138116833500631924736000000000000000000000 : Int) = (288579645564097007600930258115022386405239269494470808208408068176622391078697932178239935606663969799576492539557934315580368464548748056229758724908313359942012977227089604273 : Int) * 908635572123840191892224785101112160407394588301611328363650876127063650163836730863708780528814264712302221021898713004634011973101491088243993609517242223951872 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G036082P08LogY * q11EdgeS005G036082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G036082P08LogY) * q11EdgeS005G036082P08LogP6) / ((1 : Rat) - (q11EdgeS005G036082P08LogY ^ 2))))) + ((q11EdgeS005G036082P08LogUp - q11EdgeS005G036082P08LogDown) / q11EdgeS005G036082P08LogDown)) + ((q11EdgeS005G036082P08LogK : Rat) * L2.hi)) = N3.frac (288579645564097007600930258115022386405239269494470808208408068176622391078697932178239935606663969799576492539557934315580368464548748056229758724908313359942012977227089604273) (433271204053802581735718147802883224681565565253072418386292875350505662042539945060591116203696377140189276228856426718060499178457971138116833500631924736000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (433271204053802581735718147802883224681565565253072418386292875350505662042539945060591116203696377140189276228856426718060499178457971138116833500631924736000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (732328095816 : Int) * 433271204053802581735718147802883224681565565253072418386292875350505662042539945060591116203696377140189276228856426718060499178457971138116833500631924736000000000000000000000 ≤ (288579645563692125295377183573739104932060260594307233832834954282609471798325523312311786507987160492557092695356192126133079811272112324941025565071279959072621538929094398287 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (288579645563692125295377183573739104932060260594307233832834954282609471798325523312311786507987160492557092695356192126133079811272112324941025565071279959072621538929094398287 : Int) * 1099511627776 < ((732328095816 : Int)+1) * 433271204053802581735718147802883224681565565253072418386292875350505662042539945060591116203696377140189276228856426718060499178457971138116833500631924736000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G036082P08LogY * q11EdgeS005G036082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G036082P08LogY) * q11EdgeS005G036082P08LogP6) / ((1 : Rat) - (q11EdgeS005G036082P08LogY ^ 2))))) + ((q11EdgeS005G036082P08LogK : Rat) * L2.lo))) = N3.frac (732328095816) 1099511627776 := root129_rdn_cert (732328095816 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (433271204053802581735718147802883224681565565253072418386292875350505662042539945060591116203696377140189276228856426718060499178457971138116833500631924736000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((732328095818 : Int)-1) * 433271204053802581735718147802883224681565565253072418386292875350505662042539945060591116203696377140189276228856426718060499178457971138116833500631924736000000000000000000000 < (288579645564097007600930258115022386405239269494470808208408068176622391078697932178239935606663969799576492539557934315580368464548748056229758724908313359942012977227089604273 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (288579645564097007600930258115022386405239269494470808208408068176622391078697932178239935606663969799576492539557934315580368464548748056229758724908313359942012977227089604273 : Int) * 1099511627776 ≤ (732328095818 : Int) * 433271204053802581735718147802883224681565565253072418386292875350505662042539945060591116203696377140189276228856426718060499178457971138116833500631924736000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G036082P08LogY * q11EdgeS005G036082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G036082P08LogY) * q11EdgeS005G036082P08LogP6) / ((1 : Rat) - (q11EdgeS005G036082P08LogY ^ 2))))) + ((q11EdgeS005G036082P08LogUp - q11EdgeS005G036082P08LogDown) / q11EdgeS005G036082P08LogDown)) + ((q11EdgeS005G036082P08LogK : Rat) * L2.hi))) = N3.frac (732328095818) 1099511627776 := root129_rup_cert (732328095818 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G036082P08LogPositive.lo = N3.frac (91541011977) (137438953472) := by simp only [q11EdgeS005G036082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G036082P08LogPositive.hi = N3.frac (366164047909) (549755813888) := by simp only [q11EdgeS005G036082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (732328095816 : Int) * 137438953472 = (91541011977 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G036082P08LogY * q11EdgeS005G036082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G036082P08LogY) * q11EdgeS005G036082P08LogP6) / ((1 : Rat) - (q11EdgeS005G036082P08LogY ^ 2))))) + ((q11EdgeS005G036082P08LogK : Rat) * L2.lo))) = q11EdgeS005G036082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (732328095818 : Int) * 549755813888 = (366164047909 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G036082P08LogY * q11EdgeS005G036082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G036082P08LogY) * q11EdgeS005G036082P08LogP6) / ((1 : Rat) - (q11EdgeS005G036082P08LogY ^ 2))))) + ((q11EdgeS005G036082P08LogUp - q11EdgeS005G036082P08LogDown) / q11EdgeS005G036082P08LogDown)) + ((q11EdgeS005G036082P08LogK : Rat) * L2.hi))) = q11EdgeS005G036082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G036082P08LogValue : QI := ⟨((91541011977 : Rat) / 137438953472), ((366164047909 : Rat) / 549755813888)⟩
theorem q11EdgeS005G036082P08LogValue_exact : logI q11EdgeS005G036082P08LogArgument = q11EdgeS005G036082P08LogValue := by
  refine q11LogI082_exact q11EdgeS005G036082P08LogArgument q11EdgeS005G036082P08LogK q11EdgeS005G036082P08LogPositive q11EdgeS005G036082P08LogValue q11EdgeS005G036082P08LogK_exact q11EdgeS005G036082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082P08LogArgument = N3.frac (898062315354538694280261576682401084776226951041) (461365668752683275891641698903748484426025000000) := by simp only [q11EdgeS005G036082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (461365668752683275891641698903748484426025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 461365668752683275891641698903748484426025000000 < (898062315354538694280261576682401084776226951041 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G036082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G036082P08LogPositive.lo = N3.frac (91541011977) (137438953472) := by simp only [q11EdgeS005G036082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G036082P08LogPositive.hi = N3.frac (366164047909) (549755813888) := by simp only [q11EdgeS005G036082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G036082P08LogValue.lo = N3.frac (91541011977) (137438953472) := by simp only [q11EdgeS005G036082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G036082P08LogValue.hi = N3.frac (366164047909) (549755813888) := by simp only [q11EdgeS005G036082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (91541011977 : Int) * 137438953472 = (91541011977 : Int) * 137438953472 := by decide +kernel
  have hBridge16 : q11EdgeS005G036082P08LogPositive.lo = q11EdgeS005G036082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (366164047909 : Int) * 549755813888 = (366164047909 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G036082P08LogPositive.hi = q11EdgeS005G036082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G036082P08AtanMagnitude : Rat := ((134041071279426519334903 : Rat) / 18994566708350000000000)
def q11EdgeS005G036082P08AtanReduced : Rat := ((18994566708350000000000 : Rat) / 134041071279426519334903)
def q11EdgeS005G036082P08AtanRatio : Rat := ((-58062804446026519334903 : Rat) / 555158851826056077339612)
def q11EdgeS005G036082P08AtanDown : Rat := ((-28748856485 : Rat) / 274877906944)
def q11EdgeS005G036082P08AtanUp : Rat := ((-114995425939 : Rat) / 1099511627776)
def q11EdgeS005G036082P08AtanIndex : Nat := 1
theorem q11EdgeS005G036082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G036082P08AtanArgument = q11EdgeS005G036082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS005G036082P08AtanArgument = N3.frac (-134041071279426519334903) (18994566708350000000000) := by simp only [q11EdgeS005G036082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (18994566708350000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-134041071279426519334903 : Int) * 1 < (0 : Int) * 18994566708350000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G036082P08AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G036082P08AtanArgument) = N3.frac (134041071279426519334903) (18994566708350000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-134041071279426519334903) (18994566708350000000000))
  have hBridge8 : q11EdgeS005G036082P08AtanMagnitude = N3.frac (134041071279426519334903) (18994566708350000000000) := by simp only [q11EdgeS005G036082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (18994566708350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (18994566708350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (134041071279426519334903 : Int) * 18994566708350000000000 = (134041071279426519334903 : Int) * 18994566708350000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G036082P08AtanArgument) = q11EdgeS005G036082P08AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G036082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS005G036082P08AtanMagnitude = q11EdgeS005G036082P08AtanReduced := by
  have hBridge1 : q11EdgeS005G036082P08AtanMagnitude = N3.frac (134041071279426519334903) (18994566708350000000000) := by simp only [q11EdgeS005G036082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (18994566708350000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 18994566708350000000000 < (134041071279426519334903 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G036082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (18994566708350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (134041071279426519334903 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (134041071279426519334903 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 18994566708350000000000 * (134041071279426519334903 : Int) = (18994566708350000000000 : Int) * 1 * (134041071279426519334903 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G036082P08AtanMagnitude) = N3.frac (18994566708350000000000) (134041071279426519334903) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G036082P08AtanReduced = N3.frac (18994566708350000000000) (134041071279426519334903) := by simp only [q11EdgeS005G036082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (134041071279426519334903 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (134041071279426519334903 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (18994566708350000000000 : Int) * 134041071279426519334903 = (18994566708350000000000 : Int) * 134041071279426519334903 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G036082P08AtanMagnitude) = q11EdgeS005G036082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G036082P08AtanIndex_exact : atIdx q11EdgeS005G036082P08AtanReduced = q11EdgeS005G036082P08AtanIndex := by
  have hBridge1 : q11EdgeS005G036082P08AtanReduced = N3.frac (18994566708350000000000) (134041071279426519334903) := by simp only [q11EdgeS005G036082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (134041071279426519334903 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 134041071279426519334903 ≤ (18994566708350000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G036082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (134041071279426519334903 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (18994566708350000000000 : Int) * 8 < (3 : Int) * 134041071279426519334903 := by decide +kernel
  have hBridge25 : q11EdgeS005G036082P08AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G036082P08AtanIndex]
theorem q11EdgeS005G036082P08AtanRatio_exact : (q11EdgeS005G036082P08AtanReduced - (q11EdgeS005G036082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS005G036082P08AtanReduced * ((q11EdgeS005G036082P08AtanIndex : Rat) / 4)) = q11EdgeS005G036082P08AtanRatio := by
  have hBridge1 : q11EdgeS005G036082P08AtanReduced = N3.frac (18994566708350000000000) (134041071279426519334903) := by simp only [q11EdgeS005G036082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G036082P08AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G036082P08AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G036082P08AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G036082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (134041071279426519334903 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (536164285117706077339612 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((18994566708350000000000 : Int) * 4 - (1 : Int) * 134041071279426519334903) * (536164285117706077339612 : Int) = (-58062804446026519334903 : Int) * 134041071279426519334903 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G036082P08AtanReduced - ((q11EdgeS005G036082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (-58062804446026519334903) (536164285117706077339612) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (134041071279426519334903 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (134041071279426519334903 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (18994566708350000000000 : Int) * (1 : Int) * (134041071279426519334903 : Int) = (4748641677087500000000 : Int) * 134041071279426519334903 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G036082P08AtanReduced * ((q11EdgeS005G036082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (4748641677087500000000) (134041071279426519334903) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (134041071279426519334903 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (134041071279426519334903 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 134041071279426519334903 + (4748641677087500000000 : Int) * 1) * (134041071279426519334903 : Int) = (138789712956514019334903 : Int) * 1 * 134041071279426519334903 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G036082P08AtanReduced * ((q11EdgeS005G036082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (138789712956514019334903) (134041071279426519334903) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (536164285117706077339612 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (134041071279426519334903 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (555158851826056077339612 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (138789712956514019334903 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-58062804446026519334903 : Int) * 134041071279426519334903 * (555158851826056077339612 : Int) = (-58062804446026519334903 : Int) * 536164285117706077339612 * (138789712956514019334903 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G036082P08AtanReduced - ((q11EdgeS005G036082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G036082P08AtanReduced * ((q11EdgeS005G036082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-58062804446026519334903) (555158851826056077339612) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G036082P08AtanRatio = N3.frac (-58062804446026519334903) (555158851826056077339612) := by simp only [q11EdgeS005G036082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (555158851826056077339612 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (555158851826056077339612 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-58062804446026519334903 : Int) * 555158851826056077339612 = (-58062804446026519334903 : Int) * 555158851826056077339612 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G036082P08AtanReduced - ((q11EdgeS005G036082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G036082P08AtanReduced * ((q11EdgeS005G036082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G036082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G036082P08AtanDown_exact : rdn q11EdgeS005G036082P08AtanRatio = q11EdgeS005G036082P08AtanDown := by
  have hBridge1 : q11EdgeS005G036082P08AtanRatio = N3.frac (-58062804446026519334903) (555158851826056077339612) := by simp only [q11EdgeS005G036082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (555158851826056077339612 : Nat) := by decide +kernel
  have hInt3 : (-114995425940 : Int) * 555158851826056077339612 ≤ (-58062804446026519334903 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-58062804446026519334903 : Int) * 1099511627776 < ((-114995425940 : Int)+1) * 555158851826056077339612 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G036082P08AtanRatio) = N3.frac (-114995425940) 1099511627776 := root129_rdn_cert (-114995425940 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G036082P08AtanDown = N3.frac (-28748856485) (274877906944) := by simp only [q11EdgeS005G036082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-114995425940 : Int) * 274877906944 = (-28748856485 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G036082P08AtanRatio) = q11EdgeS005G036082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G036082P08AtanUp_exact : rup q11EdgeS005G036082P08AtanRatio = q11EdgeS005G036082P08AtanUp := by
  have hBridge1 : q11EdgeS005G036082P08AtanRatio = N3.frac (-58062804446026519334903) (555158851826056077339612) := by simp only [q11EdgeS005G036082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (555158851826056077339612 : Nat) := by decide +kernel
  have hInt3 : ((-114995425939 : Int)-1) * 555158851826056077339612 < (-58062804446026519334903 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-58062804446026519334903 : Int) * 1099511627776 ≤ (-114995425939 : Int) * 555158851826056077339612 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G036082P08AtanRatio) = N3.frac (-114995425939) 1099511627776 := root129_rup_cert (-114995425939 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G036082P08AtanUp = N3.frac (-114995425939) (1099511627776) := by simp only [q11EdgeS005G036082P08AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-114995425939 : Int) * 1099511627776 = (-114995425939 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G036082P08AtanRatio) = q11EdgeS005G036082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G036082P08AtanH0 : Rat := ((1700417317914625373787258152099666742595583257266632591818493136480224829039131816731885891375449538132380514093823993 : Rat) / (693 * 2 ^ 380))
def q11EdgeS005G036082P08AtanH1 : Rat := ((7479854545986833450249064534978139346491185089998713775434331408951180124740518933433109647711 : Rat) / (693 * 2 ^ 304))
def q11EdgeS005G036082P08AtanH2 : Rat := ((296615943094602512217128191529102412137742947052120860936863221936393133 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS005G036082P08AtanH3 : Rat := ((560424600101364274751438803783028379963494611279 : Rat) / (693 * 2 ^ 152))
def q11EdgeS005G036082P08AtanH4 : Rat := ((823698030242301418613471 : Rat) / (99 * 2 ^ 76))
def q11EdgeS005G036082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G036082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G036082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G036082P08AtanP1 : Rat := ((826496749195126555225 : Rat) / (1 * 2 ^ 76))
def q11EdgeS005G036082P08AtanP2 : Rat := ((683096876430111928112137299603974974800625 : Rat) / (1 * 2 ^ 152))
def q11EdgeS005G036082P08AtanP3 : Rat := ((564577347754832574673568421558028492934030879218077137427015625 : Rat) / (1 * 2 ^ 228))
def q11EdgeS005G036082P08AtanP4 : Rat := ((466621342588575605032471404789443049216304720407968114750256072209165603758500390625 : Rat) / (1 * 2 ^ 304))
def q11EdgeS005G036082P08AtanP5 : Rat := ((385661022754523197273818997743394029182803437850437276533859165471239598065836093899746072159473134765625 : Rat) / (1 * 2 ^ 380))
def q11EdgeS005G036082P08AtanP6 : Rat := ((318747581597881154446537516720746913455428693503683513919691793215815247835176466156199030327451042999330209090873593994140625 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS005G036082P08AtanH6_exact : hsum (-q11EdgeS005G036082P08AtanDown ^ 2) 6 0 = q11EdgeS005G036082P08AtanH6 := by
  have hBridge1 : q11EdgeS005G036082P08AtanDown = N3.frac (-28748856485) (274877906944) := by simp only [q11EdgeS005G036082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-28748856485 : Int) * (-28748856485 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (826496749195126555225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G036082P08AtanDown * q11EdgeS005G036082P08AtanDown) = N3.frac (826496749195126555225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P08AtanDown ^ 2) = (q11EdgeS005G036082P08AtanDown * q11EdgeS005G036082P08AtanDown) := pow_two q11EdgeS005G036082P08AtanDown
  have hBridge8 : (q11EdgeS005G036082P08AtanDown ^ 2) = N3.frac (826496749195126555225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082P08AtanDown ^ 2)) = N3.frac (-826496749195126555225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (826496749195126555225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082P08AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G036082P08AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G036082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G036082P08AtanH5_exact : hsum (-q11EdgeS005G036082P08AtanDown ^ 2) 5 1 = q11EdgeS005G036082P08AtanH5 := by
  have hBridge1 : q11EdgeS005G036082P08AtanDown = N3.frac (-28748856485) (274877906944) := by simp only [q11EdgeS005G036082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-28748856485 : Int) * (-28748856485 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (826496749195126555225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G036082P08AtanDown * q11EdgeS005G036082P08AtanDown) = N3.frac (826496749195126555225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P08AtanDown ^ 2) = (q11EdgeS005G036082P08AtanDown * q11EdgeS005G036082P08AtanDown) := pow_two q11EdgeS005G036082P08AtanDown
  have hBridge8 : (q11EdgeS005G036082P08AtanDown ^ 2) = N3.frac (826496749195126555225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082P08AtanDown ^ 2)) = N3.frac (-826496749195126555225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (826496749195126555225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082P08AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G036082P08AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G036082P08AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G036082P08AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-826496749195126555225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G036082P08AtanDown ^ 2)) * q11EdgeS005G036082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G036082P08AtanDown ^ 2)) * q11EdgeS005G036082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G036082P08AtanDown ^ 2)) * q11EdgeS005G036082P08AtanH6)) = q11EdgeS005G036082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G036082P08AtanDown ^ 2) 5 0 q11EdgeS005G036082P08AtanH6 q11EdgeS005G036082P08AtanH5 q11EdgeS005G036082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0313729a3926a158 : q11EdgeS005G036082P08AtanH4 = N3.frac (823698030242301418613471) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G036082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P08AtanH4_exact : hsum (-q11EdgeS005G036082P08AtanDown ^ 2) 4 2 = q11EdgeS005G036082P08AtanH4 := by
  have hBridge1 : q11EdgeS005G036082P08AtanDown = N3.frac (-28748856485) (274877906944) := by simp only [q11EdgeS005G036082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-28748856485 : Int) * (-28748856485 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (826496749195126555225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G036082P08AtanDown * q11EdgeS005G036082P08AtanDown) = N3.frac (826496749195126555225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P08AtanDown ^ 2) = (q11EdgeS005G036082P08AtanDown * q11EdgeS005G036082P08AtanDown) := pow_two q11EdgeS005G036082P08AtanDown
  have hBridge8 : (q11EdgeS005G036082P08AtanDown ^ 2) = N3.frac (826496749195126555225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082P08AtanDown ^ 2)) = N3.frac (-826496749195126555225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (826496749195126555225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082P08AtanH4 = N3.frac (823698030242301418613471) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_0313729a3926a158
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G036082P08AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G036082P08AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-826496749195126555225 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-826496749195126555225 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G036082P08AtanDown ^ 2)) * q11EdgeS005G036082P08AtanH5) = N3.frac (-826496749195126555225) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-826496749195126555225 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (823698030242301418613471 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G036082P08AtanDown ^ 2)) * q11EdgeS005G036082P08AtanH5)) = N3.frac (823698030242301418613471) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (823698030242301418613471 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (823698030242301418613471 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G036082P08AtanDown ^ 2)) * q11EdgeS005G036082P08AtanH5)) = q11EdgeS005G036082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G036082P08AtanDown ^ 2) 4 1 q11EdgeS005G036082P08AtanH5 q11EdgeS005G036082P08AtanH4 q11EdgeS005G036082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b4e74daf872959e9 : q11EdgeS005G036082P08AtanH3 = N3.frac (560424600101364274751438803783028379963494611279) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G036082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P08AtanH3_exact : hsum (-q11EdgeS005G036082P08AtanDown ^ 2) 3 3 = q11EdgeS005G036082P08AtanH3 := by
  have hBridge1 : q11EdgeS005G036082P08AtanDown = N3.frac (-28748856485) (274877906944) := by simp only [q11EdgeS005G036082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-28748856485 : Int) * (-28748856485 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (826496749195126555225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G036082P08AtanDown * q11EdgeS005G036082P08AtanDown) = N3.frac (826496749195126555225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P08AtanDown ^ 2) = (q11EdgeS005G036082P08AtanDown * q11EdgeS005G036082P08AtanDown) := pow_two q11EdgeS005G036082P08AtanDown
  have hBridge8 : (q11EdgeS005G036082P08AtanDown ^ 2) = N3.frac (826496749195126555225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082P08AtanDown ^ 2)) = N3.frac (-826496749195126555225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (826496749195126555225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082P08AtanH3 = N3.frac (560424600101364274751438803783028379963494611279) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_b4e74daf872959e9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G036082P08AtanH4 = N3.frac (823698030242301418613471) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_0313729a3926a158
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-826496749195126555225 : Int) * (823698030242301418613471 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-680783744313691163948920016995956292010435975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G036082P08AtanDown ^ 2)) * q11EdgeS005G036082P08AtanH4) = N3.frac (-680783744313691163948920016995956292010435975) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-680783744313691163948920016995956292010435975 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (560424600101364274751438803783028379963494611279 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G036082P08AtanDown ^ 2)) * q11EdgeS005G036082P08AtanH4)) = N3.frac (560424600101364274751438803783028379963494611279) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (560424600101364274751438803783028379963494611279 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (560424600101364274751438803783028379963494611279 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G036082P08AtanDown ^ 2)) * q11EdgeS005G036082P08AtanH4)) = q11EdgeS005G036082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G036082P08AtanDown ^ 2) 3 2 q11EdgeS005G036082P08AtanH4 q11EdgeS005G036082P08AtanH3 q11EdgeS005G036082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ea56cbd58d11c15d : q11EdgeS005G036082P08AtanH2 = N3.frac (296615943094602512217128191529102412137742947052120860936863221936393133) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G036082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P08AtanH2_exact : hsum (-q11EdgeS005G036082P08AtanDown ^ 2) 2 4 = q11EdgeS005G036082P08AtanH2 := by
  have hBridge1 : q11EdgeS005G036082P08AtanDown = N3.frac (-28748856485) (274877906944) := by simp only [q11EdgeS005G036082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-28748856485 : Int) * (-28748856485 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (826496749195126555225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G036082P08AtanDown * q11EdgeS005G036082P08AtanDown) = N3.frac (826496749195126555225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P08AtanDown ^ 2) = (q11EdgeS005G036082P08AtanDown * q11EdgeS005G036082P08AtanDown) := pow_two q11EdgeS005G036082P08AtanDown
  have hBridge8 : (q11EdgeS005G036082P08AtanDown ^ 2) = N3.frac (826496749195126555225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082P08AtanDown ^ 2)) = N3.frac (-826496749195126555225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (826496749195126555225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082P08AtanH2 = N3.frac (296615943094602512217128191529102412137742947052120860936863221936393133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_ea56cbd58d11c15d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G036082P08AtanH3 = N3.frac (560424600101364274751438803783028379963494611279) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_b4e74daf872959e9
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-826496749195126555225 : Int) * (560424600101364274751438803783028379963494611279 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-463189110152756365227934351154250554309142061001801346722721701382775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G036082P08AtanDown ^ 2)) * q11EdgeS005G036082P08AtanH3) = N3.frac (-463189110152756365227934351154250554309142061001801346722721701382775) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-463189110152756365227934351154250554309142061001801346722721701382775 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (296615943094602512217128191529102412137742947052120860936863221936393133 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G036082P08AtanDown ^ 2)) * q11EdgeS005G036082P08AtanH3)) = N3.frac (296615943094602512217128191529102412137742947052120860936863221936393133) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (296615943094602512217128191529102412137742947052120860936863221936393133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (296615943094602512217128191529102412137742947052120860936863221936393133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G036082P08AtanDown ^ 2)) * q11EdgeS005G036082P08AtanH3)) = q11EdgeS005G036082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G036082P08AtanDown ^ 2) 2 3 q11EdgeS005G036082P08AtanH3 q11EdgeS005G036082P08AtanH2 q11EdgeS005G036082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3f9d6de418045b54 : q11EdgeS005G036082P08AtanH1 = N3.frac (7479854545986833450249064534978139346491185089998713775434331408951180124740518933433109647711) (((693 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G036082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P08AtanH1_exact : hsum (-q11EdgeS005G036082P08AtanDown ^ 2) 1 5 = q11EdgeS005G036082P08AtanH1 := by
  have hBridge1 : q11EdgeS005G036082P08AtanDown = N3.frac (-28748856485) (274877906944) := by simp only [q11EdgeS005G036082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-28748856485 : Int) * (-28748856485 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (826496749195126555225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G036082P08AtanDown * q11EdgeS005G036082P08AtanDown) = N3.frac (826496749195126555225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P08AtanDown ^ 2) = (q11EdgeS005G036082P08AtanDown * q11EdgeS005G036082P08AtanDown) := pow_two q11EdgeS005G036082P08AtanDown
  have hBridge8 : (q11EdgeS005G036082P08AtanDown ^ 2) = N3.frac (826496749195126555225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082P08AtanDown ^ 2)) = N3.frac (-826496749195126555225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (826496749195126555225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082P08AtanH1 = N3.frac (7479854545986833450249064534978139346491185089998713775434331408951180124740518933433109647711) (((693 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_3f9d6de418045b54
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G036082P08AtanH2 = N3.frac (296615943094602512217128191529102412137742947052120860936863221936393133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_ea56cbd58d11c15d
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-826496749195126555225 : Int) * (296615943094602512217128191529102412137742947052120860936863221936393133 : Int) * (((693 * 2 ^ 304 : Nat) : Int) : Int) = (-49030422545427124599110729382922336755042092990586606916843691862613159184773532620727053985 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G036082P08AtanDown ^ 2)) * q11EdgeS005G036082P08AtanH2) = N3.frac (-49030422545427124599110729382922336755042092990586606916843691862613159184773532620727053985) (((693 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 304 : Nat) : Int) + (-49030422545427124599110729382922336755042092990586606916843691862613159184773532620727053985 : Int) * 3) * (((693 * 2 ^ 304 : Nat) : Int) : Int) = (7479854545986833450249064534978139346491185089998713775434331408951180124740518933433109647711 : Int) * 3 * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G036082P08AtanDown ^ 2)) * q11EdgeS005G036082P08AtanH2)) = N3.frac (7479854545986833450249064534978139346491185089998713775434331408951180124740518933433109647711) (((693 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (7479854545986833450249064534978139346491185089998713775434331408951180124740518933433109647711 : Int) * ((693 * 2 ^ 304 : Nat) : Int) = (7479854545986833450249064534978139346491185089998713775434331408951180124740518933433109647711 : Int) * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G036082P08AtanDown ^ 2)) * q11EdgeS005G036082P08AtanH2)) = q11EdgeS005G036082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G036082P08AtanDown ^ 2) 1 4 q11EdgeS005G036082P08AtanH2 q11EdgeS005G036082P08AtanH1 q11EdgeS005G036082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b8b55fc225990600 : q11EdgeS005G036082P08AtanH0 = N3.frac (1700417317914625373787258152099666742595583257266632591818493136480224829039131816731885891375449538132380514093823993) (((693 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G036082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P08AtanH0_exact : hsum (-q11EdgeS005G036082P08AtanDown ^ 2) 0 6 = q11EdgeS005G036082P08AtanH0 := by
  have hBridge1 : q11EdgeS005G036082P08AtanDown = N3.frac (-28748856485) (274877906944) := by simp only [q11EdgeS005G036082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-28748856485 : Int) * (-28748856485 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (826496749195126555225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G036082P08AtanDown * q11EdgeS005G036082P08AtanDown) = N3.frac (826496749195126555225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P08AtanDown ^ 2) = (q11EdgeS005G036082P08AtanDown * q11EdgeS005G036082P08AtanDown) := pow_two q11EdgeS005G036082P08AtanDown
  have hBridge8 : (q11EdgeS005G036082P08AtanDown ^ 2) = N3.frac (826496749195126555225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082P08AtanDown ^ 2)) = N3.frac (-826496749195126555225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (826496749195126555225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082P08AtanH0 = N3.frac (1700417317914625373787258152099666742595583257266632591818493136480224829039131816731885891375449538132380514093823993) (((693 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_b8b55fc225990600
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G036082P08AtanH1 = N3.frac (7479854545986833450249064534978139346491185089998713775434331408951180124740518933433109647711) (((693 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_3f9d6de418045b54
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-826496749195126555225 : Int) * (7479854545986833450249064534978139346491185089998713775434331408951180124740518933433109647711 : Int) * (((693 * 2 ^ 380 : Nat) : Int) : Int) = (-6182075466710507094577772237803530336932949885402066987017321591167995188841117874994515789253370560056560736339975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G036082P08AtanDown ^ 2)) * q11EdgeS005G036082P08AtanH1) = N3.frac (-6182075466710507094577772237803530336932949885402066987017321591167995188841117874994515789253370560056560736339975) (((693 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 380 : Nat) : Int) + (-6182075466710507094577772237803530336932949885402066987017321591167995188841117874994515789253370560056560736339975 : Int) * 1) * (((693 * 2 ^ 380 : Nat) : Int) : Int) = (1700417317914625373787258152099666742595583257266632591818493136480224829039131816731885891375449538132380514093823993 : Int) * 1 * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G036082P08AtanDown ^ 2)) * q11EdgeS005G036082P08AtanH1)) = N3.frac (1700417317914625373787258152099666742595583257266632591818493136480224829039131816731885891375449538132380514093823993) (((693 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1700417317914625373787258152099666742595583257266632591818493136480224829039131816731885891375449538132380514093823993 : Int) * ((693 * 2 ^ 380 : Nat) : Int) = (1700417317914625373787258152099666742595583257266632591818493136480224829039131816731885891375449538132380514093823993 : Int) * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G036082P08AtanDown ^ 2)) * q11EdgeS005G036082P08AtanH1)) = q11EdgeS005G036082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G036082P08AtanDown ^ 2) 0 5 q11EdgeS005G036082P08AtanH1 q11EdgeS005G036082P08AtanH0 q11EdgeS005G036082P08AtanH1_exact hBridge33
theorem q11EdgeS005G036082P08AtanP0_exact : (q11EdgeS005G036082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G036082P08AtanP0 := by
  have hBridge1 : q11EdgeS005G036082P08AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G036082P08AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G036082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_713f4f66e3a2dc8a : q11EdgeS005G036082P08AtanP1 = N3.frac (826496749195126555225) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G036082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P08AtanP1_exact : (q11EdgeS005G036082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G036082P08AtanP1 := by
  have hBridge1 : q11EdgeS005G036082P08AtanP1 = N3.frac (826496749195126555225) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_713f4f66e3a2dc8a
  have hBridge2 : q11EdgeS005G036082P08AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G036082P08AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082P08AtanDown = N3.frac (-28748856485) (274877906944) := by simp only [q11EdgeS005G036082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-28748856485 : Int) * (-28748856485 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (826496749195126555225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G036082P08AtanDown * q11EdgeS005G036082P08AtanDown) = N3.frac (826496749195126555225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P08AtanDown ^ 2) = (q11EdgeS005G036082P08AtanDown * q11EdgeS005G036082P08AtanDown) := pow_two q11EdgeS005G036082P08AtanDown
  have hBridge10 : (q11EdgeS005G036082P08AtanDown ^ 2) = N3.frac (826496749195126555225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (826496749195126555225 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (826496749195126555225 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G036082P08AtanP0 * (q11EdgeS005G036082P08AtanDown ^ 2)) = N3.frac (826496749195126555225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (826496749195126555225 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (826496749195126555225 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082P08AtanP0 * (q11EdgeS005G036082P08AtanDown ^ 2)) = q11EdgeS005G036082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P08AtanDown ^ 2) 0 q11EdgeS005G036082P08AtanP0 q11EdgeS005G036082P08AtanP1 q11EdgeS005G036082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_747c365ea75cf377 : q11EdgeS005G036082P08AtanP2 = N3.frac (683096876430111928112137299603974974800625) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G036082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P08AtanP2_exact : (q11EdgeS005G036082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G036082P08AtanP2 := by
  have hBridge1 : q11EdgeS005G036082P08AtanP2 = N3.frac (683096876430111928112137299603974974800625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_747c365ea75cf377
  have hBridge2 : q11EdgeS005G036082P08AtanP1 = N3.frac (826496749195126555225) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_713f4f66e3a2dc8a
  have hBridge3 : q11EdgeS005G036082P08AtanDown = N3.frac (-28748856485) (274877906944) := by simp only [q11EdgeS005G036082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-28748856485 : Int) * (-28748856485 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (826496749195126555225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G036082P08AtanDown * q11EdgeS005G036082P08AtanDown) = N3.frac (826496749195126555225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P08AtanDown ^ 2) = (q11EdgeS005G036082P08AtanDown * q11EdgeS005G036082P08AtanDown) := pow_two q11EdgeS005G036082P08AtanDown
  have hBridge10 : (q11EdgeS005G036082P08AtanDown ^ 2) = N3.frac (826496749195126555225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (826496749195126555225 : Int) * (826496749195126555225 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (683096876430111928112137299603974974800625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G036082P08AtanP1 * (q11EdgeS005G036082P08AtanDown ^ 2)) = N3.frac (683096876430111928112137299603974974800625) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (683096876430111928112137299603974974800625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (683096876430111928112137299603974974800625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082P08AtanP1 * (q11EdgeS005G036082P08AtanDown ^ 2)) = q11EdgeS005G036082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P08AtanDown ^ 2) 1 q11EdgeS005G036082P08AtanP1 q11EdgeS005G036082P08AtanP2 q11EdgeS005G036082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_cce5e254743c7d5d : q11EdgeS005G036082P08AtanP3 = N3.frac (564577347754832574673568421558028492934030879218077137427015625) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G036082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P08AtanP3_exact : (q11EdgeS005G036082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G036082P08AtanP3 := by
  have hBridge1 : q11EdgeS005G036082P08AtanP3 = N3.frac (564577347754832574673568421558028492934030879218077137427015625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_cce5e254743c7d5d
  have hBridge2 : q11EdgeS005G036082P08AtanP2 = N3.frac (683096876430111928112137299603974974800625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_747c365ea75cf377
  have hBridge3 : q11EdgeS005G036082P08AtanDown = N3.frac (-28748856485) (274877906944) := by simp only [q11EdgeS005G036082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-28748856485 : Int) * (-28748856485 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (826496749195126555225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G036082P08AtanDown * q11EdgeS005G036082P08AtanDown) = N3.frac (826496749195126555225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P08AtanDown ^ 2) = (q11EdgeS005G036082P08AtanDown * q11EdgeS005G036082P08AtanDown) := pow_two q11EdgeS005G036082P08AtanDown
  have hBridge10 : (q11EdgeS005G036082P08AtanDown ^ 2) = N3.frac (826496749195126555225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (683096876430111928112137299603974974800625 : Int) * (826496749195126555225 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (564577347754832574673568421558028492934030879218077137427015625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G036082P08AtanP2 * (q11EdgeS005G036082P08AtanDown ^ 2)) = N3.frac (564577347754832574673568421558028492934030879218077137427015625) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (564577347754832574673568421558028492934030879218077137427015625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (564577347754832574673568421558028492934030879218077137427015625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082P08AtanP2 * (q11EdgeS005G036082P08AtanDown ^ 2)) = q11EdgeS005G036082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P08AtanDown ^ 2) 2 q11EdgeS005G036082P08AtanP2 q11EdgeS005G036082P08AtanP3 q11EdgeS005G036082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4ce2365122ce74ca : q11EdgeS005G036082P08AtanP4 = N3.frac (466621342588575605032471404789443049216304720407968114750256072209165603758500390625) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G036082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P08AtanP4_exact : (q11EdgeS005G036082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G036082P08AtanP4 := by
  have hBridge1 : q11EdgeS005G036082P08AtanP4 = N3.frac (466621342588575605032471404789443049216304720407968114750256072209165603758500390625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_4ce2365122ce74ca
  have hBridge2 : q11EdgeS005G036082P08AtanP3 = N3.frac (564577347754832574673568421558028492934030879218077137427015625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_cce5e254743c7d5d
  have hBridge3 : q11EdgeS005G036082P08AtanDown = N3.frac (-28748856485) (274877906944) := by simp only [q11EdgeS005G036082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-28748856485 : Int) * (-28748856485 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (826496749195126555225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G036082P08AtanDown * q11EdgeS005G036082P08AtanDown) = N3.frac (826496749195126555225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P08AtanDown ^ 2) = (q11EdgeS005G036082P08AtanDown * q11EdgeS005G036082P08AtanDown) := pow_two q11EdgeS005G036082P08AtanDown
  have hBridge10 : (q11EdgeS005G036082P08AtanDown ^ 2) = N3.frac (826496749195126555225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (564577347754832574673568421558028492934030879218077137427015625 : Int) * (826496749195126555225 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (466621342588575605032471404789443049216304720407968114750256072209165603758500390625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G036082P08AtanP3 * (q11EdgeS005G036082P08AtanDown ^ 2)) = N3.frac (466621342588575605032471404789443049216304720407968114750256072209165603758500390625) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (466621342588575605032471404789443049216304720407968114750256072209165603758500390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (466621342588575605032471404789443049216304720407968114750256072209165603758500390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082P08AtanP3 * (q11EdgeS005G036082P08AtanDown ^ 2)) = q11EdgeS005G036082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P08AtanDown ^ 2) 3 q11EdgeS005G036082P08AtanP3 q11EdgeS005G036082P08AtanP4 q11EdgeS005G036082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e3ed340898e66071 : q11EdgeS005G036082P08AtanP5 = N3.frac (385661022754523197273818997743394029182803437850437276533859165471239598065836093899746072159473134765625) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G036082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P08AtanP5_exact : (q11EdgeS005G036082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G036082P08AtanP5 := by
  have hBridge1 : q11EdgeS005G036082P08AtanP5 = N3.frac (385661022754523197273818997743394029182803437850437276533859165471239598065836093899746072159473134765625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_e3ed340898e66071
  have hBridge2 : q11EdgeS005G036082P08AtanP4 = N3.frac (466621342588575605032471404789443049216304720407968114750256072209165603758500390625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_4ce2365122ce74ca
  have hBridge3 : q11EdgeS005G036082P08AtanDown = N3.frac (-28748856485) (274877906944) := by simp only [q11EdgeS005G036082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-28748856485 : Int) * (-28748856485 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (826496749195126555225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G036082P08AtanDown * q11EdgeS005G036082P08AtanDown) = N3.frac (826496749195126555225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P08AtanDown ^ 2) = (q11EdgeS005G036082P08AtanDown * q11EdgeS005G036082P08AtanDown) := pow_two q11EdgeS005G036082P08AtanDown
  have hBridge10 : (q11EdgeS005G036082P08AtanDown ^ 2) = N3.frac (826496749195126555225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (466621342588575605032471404789443049216304720407968114750256072209165603758500390625 : Int) * (826496749195126555225 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (385661022754523197273818997743394029182803437850437276533859165471239598065836093899746072159473134765625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G036082P08AtanP4 * (q11EdgeS005G036082P08AtanDown ^ 2)) = N3.frac (385661022754523197273818997743394029182803437850437276533859165471239598065836093899746072159473134765625) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (385661022754523197273818997743394029182803437850437276533859165471239598065836093899746072159473134765625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (385661022754523197273818997743394029182803437850437276533859165471239598065836093899746072159473134765625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082P08AtanP4 * (q11EdgeS005G036082P08AtanDown ^ 2)) = q11EdgeS005G036082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P08AtanDown ^ 2) 4 q11EdgeS005G036082P08AtanP4 q11EdgeS005G036082P08AtanP5 q11EdgeS005G036082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9ca80b81c2b8cd3a : q11EdgeS005G036082P08AtanP6 = N3.frac (318747581597881154446537516720746913455428693503683513919691793215815247835176466156199030327451042999330209090873593994140625) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS005G036082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P08AtanP6_exact : (q11EdgeS005G036082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G036082P08AtanP6 := by
  have hBridge1 : q11EdgeS005G036082P08AtanP6 = N3.frac (318747581597881154446537516720746913455428693503683513919691793215815247835176466156199030327451042999330209090873593994140625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_9ca80b81c2b8cd3a
  have hBridge2 : q11EdgeS005G036082P08AtanP5 = N3.frac (385661022754523197273818997743394029182803437850437276533859165471239598065836093899746072159473134765625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_e3ed340898e66071
  have hBridge3 : q11EdgeS005G036082P08AtanDown = N3.frac (-28748856485) (274877906944) := by simp only [q11EdgeS005G036082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-28748856485 : Int) * (-28748856485 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (826496749195126555225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G036082P08AtanDown * q11EdgeS005G036082P08AtanDown) = N3.frac (826496749195126555225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P08AtanDown ^ 2) = (q11EdgeS005G036082P08AtanDown * q11EdgeS005G036082P08AtanDown) := pow_two q11EdgeS005G036082P08AtanDown
  have hBridge10 : (q11EdgeS005G036082P08AtanDown ^ 2) = N3.frac (826496749195126555225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (385661022754523197273818997743394029182803437850437276533859165471239598065836093899746072159473134765625 : Int) * (826496749195126555225 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (318747581597881154446537516720746913455428693503683513919691793215815247835176466156199030327451042999330209090873593994140625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G036082P08AtanP5 * (q11EdgeS005G036082P08AtanDown ^ 2)) = N3.frac (318747581597881154446537516720746913455428693503683513919691793215815247835176466156199030327451042999330209090873593994140625) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (318747581597881154446537516720746913455428693503683513919691793215815247835176466156199030327451042999330209090873593994140625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (318747581597881154446537516720746913455428693503683513919691793215815247835176466156199030327451042999330209090873593994140625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082P08AtanP5 * (q11EdgeS005G036082P08AtanDown ^ 2)) = q11EdgeS005G036082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P08AtanDown ^ 2) 5 q11EdgeS005G036082P08AtanP5 q11EdgeS005G036082P08AtanP6 q11EdgeS005G036082P08AtanP5_exact hBridge19
def q11EdgeS005G036082P08AtanSeries : QI := ⟨((-48017452676086081311341069851524977209853482800547301061140979134472493098222311642170551560233621099419260205860926541063986594104304060597414115862265 : Rat) / (9009 * 2 ^ 494)), ((-48017452675654302757970684552166682583427353663547821486715515846011127326358004399886769600701897968797772911392967216334993972050157416560773972433159 : Rat) / (9009 * 2 ^ 494))⟩
def q11EdgeS005G036082P08AtanShifted : QI := ⟨((30929579746391555267793105755193126734898072195255948162962720139784984912017950676553881140728741264546556675852591249264372623421606416021821217768338477149654496691 : Rat) / (4295825958251953125 * 2 ^ 494)), ((30929579746597443326594731507135549276167508053426683807421469336069482819598576742407999787064713413394598175776338564419343836211587204385255932651208100840757905997 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS005G036082P08AtanPositive : QI := ⟨((314201772476269820973587262750216183826175467293793119494386505340310334221928182712328202388848849234405204038098911870608571633490479208288690864877877537436250027443 : Rat) / (4295825958251953125 * 2 ^ 494)), ((314201772476475709033487475716603792852308841020839114328239360812660016703652955069169234081865574057927614197495276340770530378408301882029668189639446698718149069389 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS005G036082P08AtanValue : QI := ⟨((-1572330797971 : Rat) / 1099511627776), ((-1572330797969 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_7e49512498270ccc : q11EdgeS005G036082P08AtanSeries.lo = N3.frac (-48017452676086081311341069851524977209853482800547301061140979134472493098222311642170551560233621099419260205860926541063986594104304060597414115862265) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G036082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e4e19f5a581dd21f : q11EdgeS005G036082P08AtanSeries.hi = N3.frac (-48017452675654302757970684552166682583427353663547821486715515846011127326358004399886769600701897968797772911392967216334993972050157416560773972433159) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G036082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P08AtanSeries_exact : atser q11EdgeS005G036082P08AtanRatio = q11EdgeS005G036082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G036082P08AtanRatio q11EdgeS005G036082P08AtanDown q11EdgeS005G036082P08AtanUp q11EdgeS005G036082P08AtanH0 q11EdgeS005G036082P08AtanP6 q11EdgeS005G036082P08AtanSeries
    q11EdgeS005G036082P08AtanDown_exact q11EdgeS005G036082P08AtanUp_exact q11EdgeS005G036082P08AtanH0_exact q11EdgeS005G036082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082P08AtanDown = N3.frac (-28748856485) (274877906944) := by simp only [q11EdgeS005G036082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G036082P08AtanUp = N3.frac (-114995425939) (1099511627776) := by simp only [q11EdgeS005G036082P08AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G036082P08AtanH0 = N3.frac (1700417317914625373787258152099666742595583257266632591818493136480224829039131816731885891375449538132380514093823993) (((693 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_b8b55fc225990600
  have hBridge7 : q11EdgeS005G036082P08AtanP6 = N3.frac (318747581597881154446537516720746913455428693503683513919691793215815247835176466156199030327451042999330209090873593994140625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_9ca80b81c2b8cd3a
  have hInt8 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-28748856485 : Int) * 1 < (0 : Int) * 274877906944 := by decide +kernel
  have hBridge11 : q11EdgeS005G036082P08AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-28748856485 : Int) * (1700417317914625373787258152099666742595583257266632591818493136480224829039131816731885891375449538132380514093823993 : Int) * (((693 * 2 ^ 418 : Nat) : Int) : Int) = (-48885053437336184353549365536359620599207859458027253761413444349627501650579661048222309214549098024127342331093865799606644605 : Int) * 274877906944 * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G036082P08AtanDown * q11EdgeS005G036082P08AtanH0) = N3.frac (-48885053437336184353549365536359620599207859458027253761413444349627501650579661048222309214549098024127342331093865799606644605) (((693 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G036082P08AtanDown) = N3.frac (28748856485) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-28748856485) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (28748856485 : Int) * (318747581597881154446537516720746913455428693503683513919691793215815247835176466156199030327451042999330209090873593994140625 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (9163628478298312289269626673373040836936834953688449160537719178593769192288195160174025515980052591051308132278567277013706759033203125 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G036082P08AtanDown) * q11EdgeS005G036082P08AtanP6) = N3.frac (9163628478298312289269626673373040836936834953688449160537719178593769192288195160174025515980052591051308132278567277013706759033203125) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (9163628478298312289269626673373040836936834953688449160537719178593769192288195160174025515980052591051308132278567277013706759033203125 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (9163628478298312289269626673373040836936834953688449160537719178593769192288195160174025515980052591051308132278567277013706759033203125 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G036082P08AtanDown) * q11EdgeS005G036082P08AtanP6) / (13 : Rat)) = N3.frac (9163628478298312289269626673373040836936834953688449160537719178593769192288195160174025515980052591051308132278567277013706759033203125) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt33 : ((-48885053437336184353549365536359620599207859458027253761413444349627501650579661048222309214549098024127342331093865799606644605 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (9163628478298312289269626673373040836936834953688449160537719178593769192288195160174025515980052591051308132278567277013706759033203125 : Int) * ((693 * 2 ^ 418 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (-48017452676086081311341069851524977209853482800547301061140979134472493098222311642170551560233621099419260205860926541063986594104304060597414115862265 : Int) * ((693 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G036082P08AtanDown * q11EdgeS005G036082P08AtanH0) - (((-q11EdgeS005G036082P08AtanDown) * q11EdgeS005G036082P08AtanP6) / (13 : Rat))) = N3.frac (-48017452676086081311341069851524977209853482800547301061140979134472493098222311642170551560233621099419260205860926541063986594104304060597414115862265) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt38 : ((-48885053437336184353549365536359620599207859458027253761413444349627501650579661048222309214549098024127342331093865799606644605 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (9163628478298312289269626673373040836936834953688449160537719178593769192288195160174025515980052591051308132278567277013706759033203125 : Int) * ((693 * 2 ^ 418 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (-48017452676073380522270148390692049507284187765947306607895166943935987819440780678070040121741619900054111852969729427992648499858363063029394096331015 : Int) * ((693 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G036082P08AtanDown * q11EdgeS005G036082P08AtanH0) + (((-q11EdgeS005G036082P08AtanDown) * q11EdgeS005G036082P08AtanP6) / (13 : Rat))) = N3.frac (-48017452676073380522270148390692049507284187765947306607895166943935987819440780678070040121741619900054111852969729427992648499858363063029394096331015) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-114995425939 : Int) * 274877906944 - (-28748856485 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge44 : (q11EdgeS005G036082P08AtanUp - q11EdgeS005G036082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt48 : ((-48017452676073380522270148390692049507284187765947306607895166943935987819440780678070040121741619900054111852969729427992648499858363063029394096331015 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 494 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (-48017452675654302757970684552166682583427353663547821486715515846011127326358004399886769600701897968797772911392967216334993972050157416560773972433159 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G036082P08AtanDown * q11EdgeS005G036082P08AtanH0) + (((-q11EdgeS005G036082P08AtanDown) * q11EdgeS005G036082P08AtanP6) / (13 : Rat))) + (q11EdgeS005G036082P08AtanUp - q11EdgeS005G036082P08AtanDown)) = N3.frac (-48017452675654302757970684552166682583427353663547821486715515846011127326358004399886769600701897968797772911392967216334993972050157416560773972433159) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G036082P08AtanSeries.lo = N3.frac (-48017452676086081311341069851524977209853482800547301061140979134472493098222311642170551560233621099419260205860926541063986594104304060597414115862265) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7e49512498270ccc
  have hBridge53 : q11EdgeS005G036082P08AtanSeries.hi = N3.frac (-48017452675654302757970684552166682583427353663547821486715515846011127326358004399886769600701897968797772911392967216334993972050157416560773972433159) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e4e19f5a581dd21f
  have hInt54 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt56 : (-48017452676086081311341069851524977209853482800547301061140979134472493098222311642170551560233621099419260205860926541063986594104304060597414115862265 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (-48017452676086081311341069851524977209853482800547301061140979134472493098222311642170551560233621099419260205860926541063986594104304060597414115862265 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G036082P08AtanDown * q11EdgeS005G036082P08AtanH0) - (((-q11EdgeS005G036082P08AtanDown) * q11EdgeS005G036082P08AtanP6) / (13 : Rat))) = q11EdgeS005G036082P08AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt60 : (-48017452675654302757970684552166682583427353663547821486715515846011127326358004399886769600701897968797772911392967216334993972050157416560773972433159 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (-48017452675654302757970684552166682583427353663547821486715515846011127326358004399886769600701897968797772911392967216334993972050157416560773972433159 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G036082P08AtanDown * q11EdgeS005G036082P08AtanH0) + (((-q11EdgeS005G036082P08AtanDown) * q11EdgeS005G036082P08AtanP6) / (13 : Rat))) + (q11EdgeS005G036082P08AtanUp - q11EdgeS005G036082P08AtanDown)) = q11EdgeS005G036082P08AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_ba6709d17a2574aa : q11EdgeS005G036082P08AtanShifted.lo = N3.frac (30929579746391555267793105755193126734898072195255948162962720139784984912017950676553881140728741264546556675852591249264372623421606416021821217768338477149654496691) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G036082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9e01b5ae07b79f05 : q11EdgeS005G036082P08AtanShifted.hi = N3.frac (30929579746597443326594731507135549276167508053426683807421469336069482819598576742407999787064713413394598175776338564419343836211587204385255932651208100840757905997) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G036082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P08AtanShifted_exact : atanS q11EdgeS005G036082P08AtanReduced = q11EdgeS005G036082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G036082P08AtanReduced q11EdgeS005G036082P08AtanRatio q11EdgeS005G036082P08AtanIndex q11EdgeS005G036082P08AtanSeries q11EdgeS005G036082P08AtanShifted
    q11EdgeS005G036082P08AtanIndex_exact q11EdgeS005G036082P08AtanRatio_exact q11EdgeS005G036082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G036082P08AtanSeries.lo = N3.frac (-48017452676086081311341069851524977209853482800547301061140979134472493098222311642170551560233621099419260205860926541063986594104304060597414115862265) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7e49512498270ccc
  have hBridge9 : q11EdgeS005G036082P08AtanSeries.hi = N3.frac (-48017452675654302757970684552166682583427353663547821486715515846011127326358004399886769600701897968797772911392967216334993972050157416560773972433159) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e4e19f5a581dd21f
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) + (-48017452676086081311341069851524977209853482800547301061140979134472493098222311642170551560233621099419260205860926541063986594104304060597414115862265 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (30929579746391555267793105755193126734898072195255948162962720139784984912017950676553881140728741264546556675852591249264372623421606416021821217768338477149654496691 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G036082P08AtanSeries.lo) = N3.frac (30929579746391555267793105755193126734898072195255948162962720139784984912017950676553881140728741264546556675852591249264372623421606416021821217768338477149654496691) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) + (-48017452675654302757970684552166682583427353663547821486715515846011127326358004399886769600701897968797772911392967216334993972050157416560773972433159 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (30929579746597443326594731507135549276167508053426683807421469336069482819598576742407999787064713413394598175776338564419343836211587204385255932651208100840757905997 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G036082P08AtanSeries.hi) = N3.frac (30929579746597443326594731507135549276167508053426683807421469336069482819598576742407999787064713413394598175776338564419343836211587204385255932651208100840757905997) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G036082P08AtanShifted.lo = N3.frac (30929579746391555267793105755193126734898072195255948162962720139784984912017950676553881140728741264546556675852591249264372623421606416021821217768338477149654496691) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ba6709d17a2574aa
  have hBridge21 : q11EdgeS005G036082P08AtanShifted.hi = N3.frac (30929579746597443326594731507135549276167508053426683807421469336069482819598576742407999787064713413394598175776338564419343836211587204385255932651208100840757905997) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9e01b5ae07b79f05
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (30929579746391555267793105755193126734898072195255948162962720139784984912017950676553881140728741264546556675852591249264372623421606416021821217768338477149654496691 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (30929579746391555267793105755193126734898072195255948162962720139784984912017950676553881140728741264546556675852591249264372623421606416021821217768338477149654496691 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G036082P08AtanSeries.lo) = q11EdgeS005G036082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (30929579746597443326594731507135549276167508053426683807421469336069482819598576742407999787064713413394598175776338564419343836211587204385255932651208100840757905997 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (30929579746597443326594731507135549276167508053426683807421469336069482819598576742407999787064713413394598175776338564419343836211587204385255932651208100840757905997 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G036082P08AtanSeries.hi) = q11EdgeS005G036082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G036082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_7e0bfb060c6ae6c5 : q11EdgeS005G036082P08AtanPositive.lo = N3.frac (314201772476269820973587262750216183826175467293793119494386505340310334221928182712328202388848849234405204038098911870608571633490479208288690864877877537436250027443) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G036082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4a91fcc54b2dc847 : q11EdgeS005G036082P08AtanPositive.hi = N3.frac (314201772476475709033487475716603792852308841020839114328239360812660016703652955069169234081865574057927614197495276340770530378408301882029668189639446698718149069389) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G036082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P08AtanPositive_exact : atanP q11EdgeS005G036082P08AtanMagnitude = q11EdgeS005G036082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G036082P08AtanMagnitude q11EdgeS005G036082P08AtanReduced q11EdgeS005G036082P08AtanShifted q11EdgeS005G036082P08AtanPositive
    q11EdgeS005G036082P08AtanReduced_exact q11EdgeS005G036082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082P08AtanMagnitude = N3.frac (134041071279426519334903) (18994566708350000000000) := by simp only [q11EdgeS005G036082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (18994566708350000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 18994566708350000000000 < (134041071279426519334903 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G036082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G036082P08AtanShifted.lo = N3.frac (30929579746391555267793105755193126734898072195255948162962720139784984912017950676553881140728741264546556675852591249264372623421606416021821217768338477149654496691) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ba6709d17a2574aa
  have hBridge24 : q11EdgeS005G036082P08AtanShifted.hi = N3.frac (30929579746597443326594731507135549276167508053426683807421469336069482819598576742407999787064713413394598175776338564419343836211587204385255932651208100840757905997) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9e01b5ae07b79f05
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (30929579746597443326594731507135549276167508053426683807421469336069482819598576742407999787064713413394598175776338564419343836211587204385255932651208100840757905997 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (314201772476269820973587262750216183826175467293793119494386505340310334221928182712328202388848849234405204038098911870608571633490479208288690864877877537436250027443 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G036082P08AtanShifted.hi) = N3.frac (314201772476269820973587262750216183826175467293793119494386505340310334221928182712328202388848849234405204038098911870608571633490479208288690864877877537436250027443) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (30929579746391555267793105755193126734898072195255948162962720139784984912017950676553881140728741264546556675852591249264372623421606416021821217768338477149654496691 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (314201772476475709033487475716603792852308841020839114328239360812660016703652955069169234081865574057927614197495276340770530378408301882029668189639446698718149069389 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G036082P08AtanShifted.lo) = N3.frac (314201772476475709033487475716603792852308841020839114328239360812660016703652955069169234081865574057927614197495276340770530378408301882029668189639446698718149069389) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G036082P08AtanPositive.lo = N3.frac (314201772476269820973587262750216183826175467293793119494386505340310334221928182712328202388848849234405204038098911870608571633490479208288690864877877537436250027443) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7e0bfb060c6ae6c5
  have hBridge46 : q11EdgeS005G036082P08AtanPositive.hi = N3.frac (314201772476475709033487475716603792852308841020839114328239360812660016703652955069169234081865574057927614197495276340770530378408301882029668189639446698718149069389) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4a91fcc54b2dc847
  have hInt47 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (314201772476269820973587262750216183826175467293793119494386505340310334221928182712328202388848849234405204038098911870608571633490479208288690864877877537436250027443 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (314201772476269820973587262750216183826175467293793119494386505340310334221928182712328202388848849234405204038098911870608571633490479208288690864877877537436250027443 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G036082P08AtanShifted.hi) = q11EdgeS005G036082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (314201772476475709033487475716603792852308841020839114328239360812660016703652955069169234081865574057927614197495276340770530378408301882029668189639446698718149069389 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (314201772476475709033487475716603792852308841020839114328239360812660016703652955069169234081865574057927614197495276340770530378408301882029668189639446698718149069389 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G036082P08AtanShifted.lo) = q11EdgeS005G036082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G036082P08AtanValue_exact : atanI q11EdgeS005G036082P08AtanArgument = q11EdgeS005G036082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G036082P08AtanArgument q11EdgeS005G036082P08AtanMagnitude q11EdgeS005G036082P08AtanPositive q11EdgeS005G036082P08AtanValue
    q11EdgeS005G036082P08AtanMagnitude_exact q11EdgeS005G036082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082P08AtanArgument = N3.frac (-134041071279426519334903) (18994566708350000000000) := by simp only [q11EdgeS005G036082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (18994566708350000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-134041071279426519334903 : Int) * 1 < (0 : Int) * 18994566708350000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G036082P08AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G036082P08AtanPositive.lo = N3.frac (314201772476269820973587262750216183826175467293793119494386505340310334221928182712328202388848849234405204038098911870608571633490479208288690864877877537436250027443) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7e0bfb060c6ae6c5
  have hBridge10 : q11EdgeS005G036082P08AtanPositive.hi = N3.frac (314201772476475709033487475716603792852308841020839114328239360812660016703652955069169234081865574057927614197495276340770530378408301882029668189639446698718149069389) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4a91fcc54b2dc847
  have hBridge11 : (-q11EdgeS005G036082P08AtanPositive.hi) = N3.frac (-314201772476475709033487475716603792852308841020839114328239360812660016703652955069169234081865574057927614197495276340770530378408301882029668189639446698718149069389) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (314201772476475709033487475716603792852308841020839114328239360812660016703652955069169234081865574057927614197495276340770530378408301882029668189639446698718149069389) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-1572330797971 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (-314201772476475709033487475716603792852308841020839114328239360812660016703652955069169234081865574057927614197495276340770530378408301882029668189639446698718149069389 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 153431250070426426727980754399540459291359762640446045920990006802914738033672148471545695935432090815367012846190948271349044914436792810959576440418464082281036251136 rfl
  have hInt14 : (-314201772476475709033487475716603792852308841020839114328239360812660016703652955069169234081865574057927614197495276340770530378408301882029668189639446698718149069389 : Int) * 1099511627776 < ((-1572330797971 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 66286192818610870244806819375511378587461492572590868907839251394467871302478386463328035959091340186030493579377428804159477061303114707199550087581535917718963748863 rfl
  have hBridge15 : (rdn (-q11EdgeS005G036082P08AtanPositive.hi)) = N3.frac (-1572330797971) 1099511627776 := root129_rdn_cert (-1572330797971 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G036082P08AtanPositive.lo) = N3.frac (-314201772476269820973587262750216183826175467293793119494386505340310334221928182712328202388848849234405204038098911870608571633490479208288690864877877537436250027443) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (314201772476269820973587262750216183826175467293793119494386505340310334221928182712328202388848849234405204038098911870608571633490479208288690864877877537436250027443) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-1572330797969 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (-314201772476269820973587262750216183826175467293793119494386505340310334221928182712328202388848849234405204038098911870608571633490479208288690864877877537436250027443 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 160090123061914880557094755505064491315432203218248921161029493563487954790852299592696206744300188186585826584969613172993698297359435034499149521482354496822398943231 rfl
  have hInt19 : (-314201772476269820973587262750216183826175467293793119494386505340310334221928182712328202388848849234405204038098911870608571633490479208288690864877877537436250027443 : Int) * 1099511627776 ≤ (-1572330797969 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 59627319827122416415692818269987346563389051994787993667799764633894654545298235342177525150223242814811679840598763902514823678380472483659977006517645503177601056768 rfl
  have hBridge20 : (rup (-q11EdgeS005G036082P08AtanPositive.lo)) = N3.frac (-1572330797969) 1099511627776 := root129_rup_cert (-1572330797969 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G036082P08AtanValue.lo = N3.frac (-1572330797971) (1099511627776) := by simp only [q11EdgeS005G036082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G036082P08AtanValue.hi = N3.frac (-1572330797969) (1099511627776) := by simp only [q11EdgeS005G036082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1572330797971 : Int) * 1099511627776 = (-1572330797971 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G036082P08AtanPositive.hi)) = q11EdgeS005G036082P08AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1572330797969 : Int) * 1099511627776 = (-1572330797969 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G036082P08AtanPositive.lo)) = q11EdgeS005G036082P08AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G036082P08 : EV := ⟨⟨((352623042261 : Rat) / 549755813888), ((705246084525 : Rat) / 1099511627776)⟩, ⟨((91541011977 : Rat) / 274877906944), ((366164047909 : Rat) / 1099511627776)⟩, ⟨((-1572330797971 : Rat) / 1099511627776), ((-1572330797969 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G036082P08AtU_exact : edge q11EdgeS005G036082P08U q11EdgeS005G036082Y = q11EdgeS005G036082P08 := by
  refine q11Edge082_exact q11EdgeS005G036082P08U q11EdgeS005G036082Y q11EdgeS005G036082P08LogArgument q11EdgeS005G036082P08AtanArgument q11EdgeS005G036082P08LogValue q11EdgeS005G036082P08AtanValue q11EdgeS005G036082P08
    q11EdgeS005G036082P08LogArgument_exact q11EdgeS005G036082P08AtanArgument_exact q11EdgeS005G036082P08LogValue_exact q11EdgeS005G036082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082P08U = N3.frac (-938287498955985635344321) (679239036534770486605000) := by simp only [q11EdgeS005G036082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-938287498955985635344321 : Int) * 1 < (0 : Int) * 679239036534770486605000 := by decide +kernel
  have hBridge19 : q11EdgeS005G036082P08U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (135847807306954097321 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 135847807306954097321 ≤ (26592393391690000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G036082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G036082P08LogValue.lo = N3.frac (91541011977) (137438953472) := by simp only [q11EdgeS005G036082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G036082P08LogValue.hi = N3.frac (366164047909) (549755813888) := by simp only [q11EdgeS005G036082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (91541011977 : Int) * (274877906944 : Int) = (91541011977 : Int) * 2 * 137438953472 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P08LogValue.lo) = N3.frac (91541011977) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (366164047909 : Int) * (1099511627776 : Int) = (366164047909 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P08LogValue.hi) = N3.frac (366164047909) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G036082P08AtanValue.lo = N3.frac (-1572330797971) (1099511627776) := by simp only [q11EdgeS005G036082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G036082P08AtanValue.hi = N3.frac (-1572330797969) (1099511627776) := by simp only [q11EdgeS005G036082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((366164047909 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-733347579867 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P08LogValue.hi) - (1 : Rat)) = N3.frac (-733347579867) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (746831218709347432149627153940480000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-938287498955985635344321 : Int) * (-733347579867 : Int) * (746831218709347432149627153940480000 : Int) = (688090866578832354833374182592385307 : Int) * 679239036534770486605000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G036082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P08LogValue.hi) - (1 : Rat))) = N3.frac (688090866578832354833374182592385307) (746831218709347432149627153940480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1166923779233355362733792428032 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (26592393391690000000 : Int) * (-1572330797971 : Int) * (1166923779233355362733792428032 : Int) = (-326656555636833475470788984375 : Int) * 135847807306954097321 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G036082Y * q11EdgeS005G036082P08AtanValue.lo) = N3.frac (-326656555636833475470788984375) (1166923779233355362733792428032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (746831218709347432149627153940480000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1166923779233355362733792428032 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (746831218709347432149627153940480000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((688090866578832354833374182592385307 : Int) * 1166923779233355362733792428032 + (-326656555636833475470788984375 : Int) * 746831218709347432149627153940480000) * (746831218709347432149627153940480000 : Int) = (479030670971258930532069232592385307 : Int) * 746831218709347432149627153940480000 * 1166923779233355362733792428032 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G036082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G036082Y * q11EdgeS005G036082P08AtanValue.lo)) = N3.frac (479030670971258930532069232592385307) (746831218709347432149627153940480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((91541011977 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-183336894967 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P08LogValue.lo) - (1 : Rat)) = N3.frac (-183336894967) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (186707804677336858037406788485120000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-938287498955985635344321 : Int) * (-183336894967 : Int) * (186707804677336858037406788485120000 : Int) = (172022716644942660583082542056932407 : Int) * 679239036534770486605000 * 274877906944 := by decide +kernel
  have hBridge67 : (q11EdgeS005G036082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P08LogValue.lo) - (1 : Rat))) = N3.frac (172022716644942660583082542056932407) (186707804677336858037406788485120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (1166923779233355362733792428032 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (26592393391690000000 : Int) * (-1572330797969 : Int) * (1166923779233355362733792428032 : Int) = (-326656555636417969324043828125 : Int) * 135847807306954097321 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G036082Y * q11EdgeS005G036082P08AtanValue.hi) = N3.frac (-326656555636417969324043828125) (1166923779233355362733792428032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (186707804677336858037406788485120000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1166923779233355362733792428032 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (186707804677336858037406788485120000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((172022716644942660583082542056932407 : Int) * 1166923779233355362733792428032 + (-326656555636417969324043828125 : Int) * 186707804677336858037406788485120000) * (186707804677336858037406788485120000 : Int) = (119757667743115785491235529556932407 : Int) * 186707804677336858037406788485120000 * 1166923779233355362733792428032 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G036082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G036082Y * q11EdgeS005G036082P08AtanValue.hi)) = N3.frac (119757667743115785491235529556932407) (186707804677336858037406788485120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (746831218709347432149627153940480000 : Nat) := by decide +kernel
  have hInt79 : (705246084522 : Int) * 746831218709347432149627153940480000 ≤ (479030670971258930532069232592385307 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (479030670971258930532069232592385307 : Int) * 1099511627776 < ((705246084522 : Int)+1) * 746831218709347432149627153940480000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G036082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G036082Y * q11EdgeS005G036082P08AtanValue.lo))) = N3.frac (705246084522) 1099511627776 := root129_rdn_cert (705246084522 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (186707804677336858037406788485120000 : Nat) := by decide +kernel
  have hInt83 : ((705246084525 : Int)-1) * 186707804677336858037406788485120000 < (119757667743115785491235529556932407 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (119757667743115785491235529556932407 : Int) * 1099511627776 ≤ (705246084525 : Int) * 186707804677336858037406788485120000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G036082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G036082Y * q11EdgeS005G036082P08AtanValue.hi))) = N3.frac (705246084525) 1099511627776 := root129_rup_cert (705246084525 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G036082P08.g.lo = N3.frac (352623042261) (549755813888) := by simp only [q11EdgeS005G036082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (705246084522 : Int) * 549755813888 = (352623042261 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G036082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G036082Y * q11EdgeS005G036082P08AtanValue.lo))) = q11EdgeS005G036082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G036082P08.g.hi = N3.frac (705246084525) (1099511627776) := by simp only [q11EdgeS005G036082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (705246084525 : Int) * 1099511627776 = (705246084525 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G036082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G036082Y * q11EdgeS005G036082P08AtanValue.hi))) = q11EdgeS005G036082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G036082P08.l.lo = N3.frac (91541011977) (274877906944) := by simp only [q11EdgeS005G036082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (91541011977 : Int) * 274877906944 = (91541011977 : Int) * 274877906944 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P08LogValue.lo) = q11EdgeS005G036082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G036082P08.l.hi = N3.frac (366164047909) (1099511627776) := by simp only [q11EdgeS005G036082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (366164047909 : Int) * 1099511627776 = (366164047909 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P08LogValue.hi) = q11EdgeS005G036082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G036082P08.a.lo = N3.frac (-1572330797971) (1099511627776) := by simp only [q11EdgeS005G036082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-1572330797971 : Int) * 1099511627776 = (-1572330797971 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G036082P08AtanValue.lo = q11EdgeS005G036082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G036082P08.a.hi = N3.frac (-1572330797969) (1099511627776) := by simp only [q11EdgeS005G036082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-1572330797969 : Int) * 1099511627776 = (-1572330797969 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G036082P08AtanValue.hi = q11EdgeS005G036082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G036082P08_exact : edge (q11EdgeS005G036082X - pinnedEdge 8) q11EdgeS005G036082Y = q11EdgeS005G036082P08 := by
  rw [q11EdgeS005G036082P08U_exact]
  exact q11EdgeS005G036082P08AtU_exact

end Li2Lean.P0.Q11Data
end
