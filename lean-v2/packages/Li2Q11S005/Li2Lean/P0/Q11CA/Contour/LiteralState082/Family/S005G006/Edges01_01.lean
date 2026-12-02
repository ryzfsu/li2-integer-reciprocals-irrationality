/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G006.Coordinates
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

def q11EdgeS005G006082P01U : Rat := ((3945443108717132947823 : Rat) / 4657381742732039322500)
def q11EdgeS005G006082P01LogArgument : Rat := ((43850335316776232685335862572621305640439329 : Rat) / 21691204697533727714610981159686259006250000)
def q11EdgeS005G006082P01AtanArgument : Rat := ((3945443108717132947823 : Rat) / 5318252907925000000000)
theorem q11EdgeS005G006082P01U_exact : q11EdgeS005G006082X - pinnedEdge 1 = q11EdgeS005G006082P01U := by
  have hBridge1 : q11EdgeS005G006082X = N3.frac (11383922524483295387521) (9314763485464078645000) := by simp only [q11EdgeS005G006082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4657381742732039322500 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((11383922524483295387521 : Int) * 32 - (12 : Int) * 9314763485464078645000) * (4657381742732039322500 : Int) = (3945443108717132947823 : Int) * 9314763485464078645000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G006082X - pinnedEdge 1) = N3.frac (3945443108717132947823) (4657381742732039322500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G006082P01U = N3.frac (3945443108717132947823) (4657381742732039322500) := by simp only [q11EdgeS005G006082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (4657381742732039322500 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (4657381742732039322500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (3945443108717132947823 : Int) * 4657381742732039322500 = (3945443108717132947823 : Int) * 4657381742732039322500 := by decide +kernel
  have hBridge12 : (q11EdgeS005G006082X - pinnedEdge 1) = q11EdgeS005G006082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G006082P01LogArgument_exact : q11EdgeS005G006082P01U ^ 2 + q11EdgeS005G006082Y ^ 2 = q11EdgeS005G006082P01LogArgument := by
  have hBridge1 : q11EdgeS005G006082P01U = N3.frac (3945443108717132947823) (4657381742732039322500) := by simp only [q11EdgeS005G006082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (4657381742732039322500 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (4657381742732039322500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (21691204697533727714610981159686259006250000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (3945443108717132947823 : Int) * (3945443108717132947823 : Int) * (21691204697533727714610981159686259006250000 : Int) = (15566521324123514157530237572621305640439329 : Int) * 4657381742732039322500 * 4657381742732039322500 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082P01U * q11EdgeS005G006082P01U) = N3.frac (15566521324123514157530237572621305640439329) (21691204697533727714610981159686259006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P01U ^ 2) = (q11EdgeS005G006082P01U * q11EdgeS005G006082P01U) := pow_two q11EdgeS005G006082P01U
  have hBridge8 : (q11EdgeS005G006082P01U ^ 2) = N3.frac (15566521324123514157530237572621305640439329) (21691204697533727714610981159686259006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082Y = N3.frac (2127301163170000000) (1862952697092815729) := by simp only [q11EdgeS005G006082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1862952697092815729 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1862952697092815729 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3470592751605396434337756985549801441 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2127301163170000000 : Int) * (2127301163170000000 : Int) * (3470592751605396434337756985549801441 : Int) = (4525410238824434964448900000000000000 : Int) * 1862952697092815729 * 1862952697092815729 := by decide +kernel
  have hBridge14 : (q11EdgeS005G006082Y * q11EdgeS005G006082Y) = N3.frac (4525410238824434964448900000000000000) (3470592751605396434337756985549801441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G006082Y ^ 2) = (q11EdgeS005G006082Y * q11EdgeS005G006082Y) := pow_two q11EdgeS005G006082Y
  have hBridge16 : (q11EdgeS005G006082Y ^ 2) = N3.frac (4525410238824434964448900000000000000) (3470592751605396434337756985549801441) := hBridge15.trans hBridge14
  have hInt17 : (21691204697533727714610981159686259006250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3470592751605396434337756985549801441 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (21691204697533727714610981159686259006250000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((15566521324123514157530237572621305640439329 : Int) * 3470592751605396434337756985549801441 + (4525410238824434964448900000000000000 : Int) * 21691204697533727714610981159686259006250000) * (21691204697533727714610981159686259006250000 : Int) = (43850335316776232685335862572621305640439329 : Int) * 21691204697533727714610981159686259006250000 * 3470592751605396434337756985549801441 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G006082P01U ^ 2) + (q11EdgeS005G006082Y ^ 2)) = N3.frac (43850335316776232685335862572621305640439329) (21691204697533727714610981159686259006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G006082P01LogArgument = N3.frac (43850335316776232685335862572621305640439329) (21691204697533727714610981159686259006250000) := by simp only [q11EdgeS005G006082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (21691204697533727714610981159686259006250000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (21691204697533727714610981159686259006250000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (43850335316776232685335862572621305640439329 : Int) * 21691204697533727714610981159686259006250000 = (43850335316776232685335862572621305640439329 : Int) * 21691204697533727714610981159686259006250000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G006082P01U ^ 2) + (q11EdgeS005G006082Y ^ 2)) = q11EdgeS005G006082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G006082P01AtanArgument_exact : q11EdgeS005G006082P01U / q11EdgeS005G006082Y = q11EdgeS005G006082P01AtanArgument := by
  have hBridge1 : q11EdgeS005G006082P01U = N3.frac (3945443108717132947823) (4657381742732039322500) := by simp only [q11EdgeS005G006082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082Y = N3.frac (2127301163170000000) (1862952697092815729) := by simp only [q11EdgeS005G006082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (4657381742732039322500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1862952697092815729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (5318252907925000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2127301163170000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (3945443108717132947823 : Int) * 1862952697092815729 * (5318252907925000000000 : Int) = (3945443108717132947823 : Int) * 4657381742732039322500 * (2127301163170000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082P01U / q11EdgeS005G006082Y) = N3.frac (3945443108717132947823) (5318252907925000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G006082P01AtanArgument = N3.frac (3945443108717132947823) (5318252907925000000000) := by simp only [q11EdgeS005G006082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (5318252907925000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (5318252907925000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3945443108717132947823 : Int) * 5318252907925000000000 = (3945443108717132947823 : Int) * 5318252907925000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G006082P01U / q11EdgeS005G006082Y) = q11EdgeS005G006082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G006082P01LogK : Int := 1
def q11EdgeS005G006082P01LogDown : Rat := ((1111371042663 : Rat) / 1099511627776)
def q11EdgeS005G006082P01LogUp : Rat := ((138921380333 : Rat) / 137438953472)
def q11EdgeS005G006082P01LogY : Rat := ((11859414887 : Rat) / 2210882670439)
theorem q11EdgeS005G006082P01LogK_exact : logRed q11EdgeS005G006082P01LogArgument = q11EdgeS005G006082P01LogK := by
  have hBridge1 : q11EdgeS005G006082P01LogArgument = N3.frac (43850335316776232685335862572621305640439329) (21691204697533727714610981159686259006250000) := by simp only [q11EdgeS005G006082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (21691204697533727714610981159686259006250000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-4811244294745193297184566138006660501785231 : Int) * 43850335316776232685335862572621305640439329 + (9726277473168235626469106596597809691864743 : Int) * 21691204697533727714610981159686259006250000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G006082P01LogArgument.num = (43850335316776232685335862572621305640439329 : Int) ∧ q11EdgeS005G006082P01LogArgument.den = (21691204697533727714610981159686259006250000 : Nat) := N3.canonical hInt2 (-4811244294745193297184566138006660501785231) (9726277473168235626469106596597809691864743) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 43850335316776232685335862572621305640439329 := by decide +kernel
  have hInt6 : (43850335316776232685335862572621305640439329 : Nat) < 2 ^ (144 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 43850335316776232685335862572621305640439329 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 143 ≤ 21691204697533727714610981159686259006250000 := by decide +kernel
  have hInt9 : (21691204697533727714610981159686259006250000 : Nat) < 2 ^ (143 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 21691204697533727714610981159686259006250000 = 143 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (21691204697533727714610981159686259006250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (43382409395067455429221962319372518012500000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (43850335316776232685335862572621305640439329 : Int) * 1 * (43382409395067455429221962319372518012500000 : Int) = (43850335316776232685335862572621305640439329 : Int) * 21691204697533727714610981159686259006250000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G006082P01LogArgument / pow2z (1 : Int)) = N3.frac (43850335316776232685335862572621305640439329) (43382409395067455429221962319372518012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (43382409395067455429221962319372518012500000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (43850335316776232685335862572621305640439329 : Int) * 3 ≤ (4 : Int) * 43382409395067455429221962319372518012500000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G006082P01LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (43382409395067455429221962319372518012500000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 43382409395067455429221962319372518012500000 ≤ (43850335316776232685335862572621305640439329 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G006082P01LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 143 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G006082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G006082P01LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 43850335316776232685335862572621305640439329 : Int) - (Nat.log2 21691204697533727714610981159686259006250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G006082P01LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G006082P01LogDown_exact : rdn (q11EdgeS005G006082P01LogArgument / pow2z q11EdgeS005G006082P01LogK) = q11EdgeS005G006082P01LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G006082P01LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G006082P01LogK]
  have hBridge8 : pow2z q11EdgeS005G006082P01LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082P01LogArgument = N3.frac (43850335316776232685335862572621305640439329) (21691204697533727714610981159686259006250000) := by simp only [q11EdgeS005G006082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (21691204697533727714610981159686259006250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (43382409395067455429221962319372518012500000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (43850335316776232685335862572621305640439329 : Int) * 1 * (43382409395067455429221962319372518012500000 : Int) = (43850335316776232685335862572621305640439329 : Int) * 21691204697533727714610981159686259006250000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082P01LogArgument / pow2z q11EdgeS005G006082P01LogK) = N3.frac (43850335316776232685335862572621305640439329) (43382409395067455429221962319372518012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (43382409395067455429221962319372518012500000 : Nat) := by decide +kernel
  have hInt17 : (1111371042663 : Int) * 43382409395067455429221962319372518012500000 ≤ (43850335316776232685335862572621305640439329 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (43850335316776232685335862572621305640439329 : Int) * 1099511627776 < ((1111371042663 : Int)+1) * 43382409395067455429221962319372518012500000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G006082P01LogArgument / pow2z q11EdgeS005G006082P01LogK)) = N3.frac (1111371042663) 1099511627776 := root129_rdn_cert (1111371042663 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G006082P01LogDown = N3.frac (1111371042663) (1099511627776) := by simp only [q11EdgeS005G006082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1111371042663 : Int) * 1099511627776 = (1111371042663 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G006082P01LogArgument / pow2z q11EdgeS005G006082P01LogK)) = q11EdgeS005G006082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G006082P01LogUp_exact : rup (q11EdgeS005G006082P01LogArgument / pow2z q11EdgeS005G006082P01LogK) = q11EdgeS005G006082P01LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G006082P01LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G006082P01LogK]
  have hBridge8 : pow2z q11EdgeS005G006082P01LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082P01LogArgument = N3.frac (43850335316776232685335862572621305640439329) (21691204697533727714610981159686259006250000) := by simp only [q11EdgeS005G006082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (21691204697533727714610981159686259006250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (43382409395067455429221962319372518012500000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (43850335316776232685335862572621305640439329 : Int) * 1 * (43382409395067455429221962319372518012500000 : Int) = (43850335316776232685335862572621305640439329 : Int) * 21691204697533727714610981159686259006250000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082P01LogArgument / pow2z q11EdgeS005G006082P01LogK) = N3.frac (43850335316776232685335862572621305640439329) (43382409395067455429221962319372518012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (43382409395067455429221962319372518012500000 : Nat) := by decide +kernel
  have hInt17 : ((1111371042664 : Int)-1) * 43382409395067455429221962319372518012500000 < (43850335316776232685335862572621305640439329 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (43850335316776232685335862572621305640439329 : Int) * 1099511627776 ≤ (1111371042664 : Int) * 43382409395067455429221962319372518012500000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G006082P01LogArgument / pow2z q11EdgeS005G006082P01LogK)) = N3.frac (1111371042664) 1099511627776 := root129_rup_cert (1111371042664 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G006082P01LogUp = N3.frac (138921380333) (137438953472) := by simp only [q11EdgeS005G006082P01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1111371042664 : Int) * 137438953472 = (138921380333 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G006082P01LogArgument / pow2z q11EdgeS005G006082P01LogK)) = q11EdgeS005G006082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G006082P01LogY_exact : logCoordinate q11EdgeS005G006082P01LogDown = q11EdgeS005G006082P01LogY := by
  have hBridge1 : q11EdgeS005G006082P01LogDown = N3.frac (1111371042663) (1099511627776) := by simp only [q11EdgeS005G006082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1111371042663 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (11859414887 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G006082P01LogDown - (1 : Rat)) = N3.frac (11859414887) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1111371042663 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2210882670439 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G006082P01LogDown + (1 : Rat)) = N3.frac (2210882670439) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2210882670439 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2210882670439 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (11859414887 : Int) * 1099511627776 * (2210882670439 : Int) = (11859414887 : Int) * 1099511627776 * (2210882670439 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G006082P01LogDown - (1 : Rat)) / (q11EdgeS005G006082P01LogDown + (1 : Rat))) = N3.frac (11859414887) (2210882670439) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G006082P01LogDown = ((q11EdgeS005G006082P01LogDown - (1 : Rat)) / (q11EdgeS005G006082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G006082P01LogDown = N3.frac (11859414887) (2210882670439) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G006082P01LogY = N3.frac (11859414887) (2210882670439) := by simp only [q11EdgeS005G006082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2210882670439 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2210882670439 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (11859414887 : Int) * 2210882670439 = (11859414887 : Int) * 2210882670439 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G006082P01LogDown = q11EdgeS005G006082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G006082P01LogH0 : Rat := ((9668617069728343229409278290697382237601456068501296865655827392009142296936009497025803399891127155915257261387493300448092588 : Rat) / 9668524335177715959277854175829095189993064583400633369071851083464133471865381581431032118284495840047837678923064058941137465)
def q11EdgeS005G006082P01LogH1 : Rat := ((659348536616005108827421792755878680644127576462946694421655956045268624169475827582483971238132338467 : Rat) / 1978011460366526429570452581108864653456711558086068739077790682647927261794957850559831703817479118665)
def q11EdgeS005G006082P01LogH2 : Rat := ((80934993101618986094070893329207232179009398311352480570671597170839353374048 : Rat) / 404666648363915281462553249694741653163091443766670265862877546648935492715865)
def q11EdgeS005G006082P01LogH3 : Rat := ((2365416905169438259480034494079774783569374864546575 : Rat) / 16557547777578676313280791853641902730257467222561813)
def q11EdgeS005G006082P01LogH4 : Rat := ((53769289818415480703984852 : Rat) / 483912216062300904560819379)
def q11EdgeS005G006082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G006082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G006082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G006082P01LogP1 : Rat := ((140645721461997222769 : Rat) / 4888002182447483884452721)
def q11EdgeS005G006082P01LogP2 : Rat := ((19781218965565706206128676744269012027361 : Rat) / 23892565335611365531429714074519340159101684303841)
def q11EdgeS005G006082P01LogP3 : Rat := ((2782143812809731147311969669693283917447099965949240240182609 : Rat) / 116786911504737454967547835409737850840719031390092428820455280418163201361)
def q11EdgeS005G006082P01LogP4 : Rat := ((391296623763656387891901582799829772456511291981979191724359672256032875412624321 : Rat) / 570854678316457844031876646784665123652730608394247832345682736694928502682527518199085628807353281)
def q11EdgeS005G006082P01LogP5 : Rat := ((55034195954883139729007707616787986864208625926316410153432243540374997109261969275374262223944364849 : Rat) / 2790338913471202297049885765030041901873900312669735460049596272284021204001553125954121823458728958166764120901317188727601)
def q11EdgeS005G006082P01LogP6 : Rat := ((7740324195155468346410978231064866303806368939372902685132990038619243767675154231900293707824435188599307222005666046881 : Rat) / 13639182698815377718082932331596784910925730477543594564085722063511037248656547444542334003291164706571280076786746586377602107531735132480232252321)
theorem q11EdgeS005G006082P01LogH6_exact : hsum (q11EdgeS005G006082P01LogY ^ 2) 6 0 = q11EdgeS005G006082P01LogH6 := by
  have hBridge1 : q11EdgeS005G006082P01LogY = N3.frac (11859414887) (2210882670439) := by simp only [q11EdgeS005G006082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2210882670439 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2210882670439 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4888002182447483884452721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (11859414887 : Int) * (11859414887 : Int) * (4888002182447483884452721 : Int) = (140645721461997222769 : Int) * 2210882670439 * 2210882670439 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082P01LogY * q11EdgeS005G006082P01LogY) = N3.frac (140645721461997222769) (4888002182447483884452721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P01LogY ^ 2) = (q11EdgeS005G006082P01LogY * q11EdgeS005G006082P01LogY) := pow_two q11EdgeS005G006082P01LogY
  have hBridge8 : (q11EdgeS005G006082P01LogY ^ 2) = N3.frac (140645721461997222769) (4888002182447483884452721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082P01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G006082P01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G006082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G006082P01LogH5_exact : hsum (q11EdgeS005G006082P01LogY ^ 2) 5 1 = q11EdgeS005G006082P01LogH5 := by
  have hBridge1 : q11EdgeS005G006082P01LogY = N3.frac (11859414887) (2210882670439) := by simp only [q11EdgeS005G006082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2210882670439 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2210882670439 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4888002182447483884452721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (11859414887 : Int) * (11859414887 : Int) * (4888002182447483884452721 : Int) = (140645721461997222769 : Int) * 2210882670439 * 2210882670439 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082P01LogY * q11EdgeS005G006082P01LogY) = N3.frac (140645721461997222769) (4888002182447483884452721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P01LogY ^ 2) = (q11EdgeS005G006082P01LogY * q11EdgeS005G006082P01LogY) := pow_two q11EdgeS005G006082P01LogY
  have hBridge8 : (q11EdgeS005G006082P01LogY ^ 2) = N3.frac (140645721461997222769) (4888002182447483884452721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082P01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G006082P01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G006082P01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G006082P01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4888002182447483884452721 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (140645721461997222769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4888002182447483884452721 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G006082P01LogY ^ 2) * q11EdgeS005G006082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G006082P01LogY ^ 2) * q11EdgeS005G006082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G006082P01LogY ^ 2) * q11EdgeS005G006082P01LogH6)) = q11EdgeS005G006082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G006082P01LogY ^ 2) 5 0 q11EdgeS005G006082P01LogH6 q11EdgeS005G006082P01LogH5 q11EdgeS005G006082P01LogH6_exact hBridge32
theorem q11EdgeS005G006082P01LogH4_exact : hsum (q11EdgeS005G006082P01LogY ^ 2) 4 2 = q11EdgeS005G006082P01LogH4 := by
  have hBridge1 : q11EdgeS005G006082P01LogY = N3.frac (11859414887) (2210882670439) := by simp only [q11EdgeS005G006082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2210882670439 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2210882670439 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4888002182447483884452721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (11859414887 : Int) * (11859414887 : Int) * (4888002182447483884452721 : Int) = (140645721461997222769 : Int) * 2210882670439 * 2210882670439 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082P01LogY * q11EdgeS005G006082P01LogY) = N3.frac (140645721461997222769) (4888002182447483884452721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P01LogY ^ 2) = (q11EdgeS005G006082P01LogY * q11EdgeS005G006082P01LogY) := pow_two q11EdgeS005G006082P01LogY
  have hBridge8 : (q11EdgeS005G006082P01LogY ^ 2) = N3.frac (140645721461997222769) (4888002182447483884452721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082P01LogH4 = N3.frac (53769289818415480703984852) (483912216062300904560819379) := by simp only [q11EdgeS005G006082P01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G006082P01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G006082P01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4888002182447483884452721 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (53768024006922322728979931 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (140645721461997222769 : Int) * (1 : Int) * (53768024006922322728979931 : Int) = (140645721461997222769 : Int) * 4888002182447483884452721 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G006082P01LogY ^ 2) * q11EdgeS005G006082P01LogH5) = N3.frac (140645721461997222769) (53768024006922322728979931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (53768024006922322728979931 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (483912216062300904560819379 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 53768024006922322728979931 + (140645721461997222769 : Int) * 9) * (483912216062300904560819379 : Int) = (53769289818415480703984852 : Int) * 9 * 53768024006922322728979931 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G006082P01LogY ^ 2) * q11EdgeS005G006082P01LogH5)) = N3.frac (53769289818415480703984852) (483912216062300904560819379) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (483912216062300904560819379 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (483912216062300904560819379 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (53769289818415480703984852 : Int) * 483912216062300904560819379 = (53769289818415480703984852 : Int) * 483912216062300904560819379 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G006082P01LogY ^ 2) * q11EdgeS005G006082P01LogH5)) = q11EdgeS005G006082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G006082P01LogY ^ 2) 4 1 q11EdgeS005G006082P01LogH5 q11EdgeS005G006082P01LogH4 q11EdgeS005G006082P01LogH5_exact hBridge32
theorem q11EdgeS005G006082P01LogH3_exact : hsum (q11EdgeS005G006082P01LogY ^ 2) 3 3 = q11EdgeS005G006082P01LogH3 := by
  have hBridge1 : q11EdgeS005G006082P01LogY = N3.frac (11859414887) (2210882670439) := by simp only [q11EdgeS005G006082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2210882670439 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2210882670439 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4888002182447483884452721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (11859414887 : Int) * (11859414887 : Int) * (4888002182447483884452721 : Int) = (140645721461997222769 : Int) * 2210882670439 * 2210882670439 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082P01LogY * q11EdgeS005G006082P01LogY) = N3.frac (140645721461997222769) (4888002182447483884452721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P01LogY ^ 2) = (q11EdgeS005G006082P01LogY * q11EdgeS005G006082P01LogY) := pow_two q11EdgeS005G006082P01LogY
  have hBridge8 : (q11EdgeS005G006082P01LogY ^ 2) = N3.frac (140645721461997222769) (4888002182447483884452721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082P01LogH3 = N3.frac (2365416905169438259480034494079774783569374864546575) (16557547777578676313280791853641902730257467222561813) := by simp only [q11EdgeS005G006082P01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G006082P01LogH4 = N3.frac (53769289818415480703984852) (483912216062300904560819379) := by simp only [q11EdgeS005G006082P01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4888002182447483884452721 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (483912216062300904560819379 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2365363968225525187611541693377414675751066746080259 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (140645721461997222769 : Int) * (53769289818415480703984852 : Int) * (2365363968225525187611541693377414675751066746080259 : Int) = (7562420559010266927542957480015402615445495188 : Int) * 4888002182447483884452721 * 483912216062300904560819379 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G006082P01LogY ^ 2) * q11EdgeS005G006082P01LogH4) = N3.frac (7562420559010266927542957480015402615445495188) (2365363968225525187611541693377414675751066746080259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2365363968225525187611541693377414675751066746080259 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (16557547777578676313280791853641902730257467222561813 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2365363968225525187611541693377414675751066746080259 + (7562420559010266927542957480015402615445495188 : Int) * 7) * (16557547777578676313280791853641902730257467222561813 : Int) = (2365416905169438259480034494079774783569374864546575 : Int) * 7 * 2365363968225525187611541693377414675751066746080259 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G006082P01LogY ^ 2) * q11EdgeS005G006082P01LogH4)) = N3.frac (2365416905169438259480034494079774783569374864546575) (16557547777578676313280791853641902730257467222561813) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16557547777578676313280791853641902730257467222561813 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (16557547777578676313280791853641902730257467222561813 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2365416905169438259480034494079774783569374864546575 : Int) * 16557547777578676313280791853641902730257467222561813 = (2365416905169438259480034494079774783569374864546575 : Int) * 16557547777578676313280791853641902730257467222561813 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G006082P01LogY ^ 2) * q11EdgeS005G006082P01LogH4)) = q11EdgeS005G006082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G006082P01LogY ^ 2) 3 2 q11EdgeS005G006082P01LogH4 q11EdgeS005G006082P01LogH3 q11EdgeS005G006082P01LogH4_exact hBridge32
theorem q11EdgeS005G006082P01LogH2_exact : hsum (q11EdgeS005G006082P01LogY ^ 2) 2 4 = q11EdgeS005G006082P01LogH2 := by
  have hBridge1 : q11EdgeS005G006082P01LogY = N3.frac (11859414887) (2210882670439) := by simp only [q11EdgeS005G006082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2210882670439 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2210882670439 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4888002182447483884452721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (11859414887 : Int) * (11859414887 : Int) * (4888002182447483884452721 : Int) = (140645721461997222769 : Int) * 2210882670439 * 2210882670439 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082P01LogY * q11EdgeS005G006082P01LogY) = N3.frac (140645721461997222769) (4888002182447483884452721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P01LogY ^ 2) = (q11EdgeS005G006082P01LogY * q11EdgeS005G006082P01LogY) := pow_two q11EdgeS005G006082P01LogY
  have hBridge8 : (q11EdgeS005G006082P01LogY ^ 2) = N3.frac (140645721461997222769) (4888002182447483884452721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082P01LogH2 = N3.frac (80934993101618986094070893329207232179009398311352480570671597170839353374048) (404666648363915281462553249694741653163091443766670265862877546648935492715865) := by simp only [q11EdgeS005G006082P01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G006082P01LogH3 = N3.frac (2365416905169438259480034494079774783569374864546575) (16557547777578676313280791853641902730257467222561813) := by simp only [q11EdgeS005G006082P01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4888002182447483884452721 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (16557547777578676313280791853641902730257467222561813 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (80933329672783056292510649938948330632618288753334053172575509329787098543173 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (140645721461997222769 : Int) * (2365416905169438259480034494079774783569374864546575 : Int) * (80933329672783056292510649938948330632618288753334053172575509329787098543173 : Int) = (332685767185960312048678051780309278221911603685479619217568210450966175 : Int) * 4888002182447483884452721 * 16557547777578676313280791853641902730257467222561813 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G006082P01LogY ^ 2) * q11EdgeS005G006082P01LogH3) = N3.frac (332685767185960312048678051780309278221911603685479619217568210450966175) (80933329672783056292510649938948330632618288753334053172575509329787098543173) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (80933329672783056292510649938948330632618288753334053172575509329787098543173 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (404666648363915281462553249694741653163091443766670265862877546648935492715865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 80933329672783056292510649938948330632618288753334053172575509329787098543173 + (332685767185960312048678051780309278221911603685479619217568210450966175 : Int) * 5) * (404666648363915281462553249694741653163091443766670265862877546648935492715865 : Int) = (80934993101618986094070893329207232179009398311352480570671597170839353374048 : Int) * 5 * 80933329672783056292510649938948330632618288753334053172575509329787098543173 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G006082P01LogY ^ 2) * q11EdgeS005G006082P01LogH3)) = N3.frac (80934993101618986094070893329207232179009398311352480570671597170839353374048) (404666648363915281462553249694741653163091443766670265862877546648935492715865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (404666648363915281462553249694741653163091443766670265862877546648935492715865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (404666648363915281462553249694741653163091443766670265862877546648935492715865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (80934993101618986094070893329207232179009398311352480570671597170839353374048 : Int) * 404666648363915281462553249694741653163091443766670265862877546648935492715865 = (80934993101618986094070893329207232179009398311352480570671597170839353374048 : Int) * 404666648363915281462553249694741653163091443766670265862877546648935492715865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G006082P01LogY ^ 2) * q11EdgeS005G006082P01LogH3)) = q11EdgeS005G006082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G006082P01LogY ^ 2) 2 3 q11EdgeS005G006082P01LogH3 q11EdgeS005G006082P01LogH2 q11EdgeS005G006082P01LogH3_exact hBridge32
theorem q11EdgeS005G006082P01LogH1_exact : hsum (q11EdgeS005G006082P01LogY ^ 2) 1 5 = q11EdgeS005G006082P01LogH1 := by
  have hBridge1 : q11EdgeS005G006082P01LogY = N3.frac (11859414887) (2210882670439) := by simp only [q11EdgeS005G006082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2210882670439 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2210882670439 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4888002182447483884452721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (11859414887 : Int) * (11859414887 : Int) * (4888002182447483884452721 : Int) = (140645721461997222769 : Int) * 2210882670439 * 2210882670439 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082P01LogY * q11EdgeS005G006082P01LogY) = N3.frac (140645721461997222769) (4888002182447483884452721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P01LogY ^ 2) = (q11EdgeS005G006082P01LogY * q11EdgeS005G006082P01LogY) := pow_two q11EdgeS005G006082P01LogY
  have hBridge8 : (q11EdgeS005G006082P01LogY ^ 2) = N3.frac (140645721461997222769) (4888002182447483884452721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082P01LogH1 = N3.frac (659348536616005108827421792755878680644127576462946694421655956045268624169475827582483971238132338467) (1978011460366526429570452581108864653456711558086068739077790682647927261794957850559831703817479118665) := by simp only [q11EdgeS005G006082P01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G006082P01LogH2 = N3.frac (80934993101618986094070893329207232179009398311352480570671597170839353374048) (404666648363915281462553249694741653163091443766670265862877546648935492715865) := by simp only [q11EdgeS005G006082P01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4888002182447483884452721 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (404666648363915281462553249694741653163091443766670265862877546648935492715865 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1978011460366526429570452581108864653456711558086068739077790682647927261794957850559831703817479118665 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (140645721461997222769 : Int) * (80934993101618986094070893329207232179009398311352480570671597170839353374048 : Int) * (1978011460366526429570452581108864653456711558086068739077790682647927261794957850559831703817479118665 : Int) = (11383160496298970604265719590462825223723767590448062392395162626203571156544062540069965639298912 : Int) * 4888002182447483884452721 * 404666648363915281462553249694741653163091443766670265862877546648935492715865 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G006082P01LogY ^ 2) * q11EdgeS005G006082P01LogH2) = N3.frac (11383160496298970604265719590462825223723767590448062392395162626203571156544062540069965639298912) (1978011460366526429570452581108864653456711558086068739077790682647927261794957850559831703817479118665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1978011460366526429570452581108864653456711558086068739077790682647927261794957850559831703817479118665 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1978011460366526429570452581108864653456711558086068739077790682647927261794957850559831703817479118665 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1978011460366526429570452581108864653456711558086068739077790682647927261794957850559831703817479118665 + (11383160496298970604265719590462825223723767590448062392395162626203571156544062540069965639298912 : Int) * 3) * (1978011460366526429570452581108864653456711558086068739077790682647927261794957850559831703817479118665 : Int) = (659348536616005108827421792755878680644127576462946694421655956045268624169475827582483971238132338467 : Int) * 3 * 1978011460366526429570452581108864653456711558086068739077790682647927261794957850559831703817479118665 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G006082P01LogY ^ 2) * q11EdgeS005G006082P01LogH2)) = N3.frac (659348536616005108827421792755878680644127576462946694421655956045268624169475827582483971238132338467) (1978011460366526429570452581108864653456711558086068739077790682647927261794957850559831703817479118665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1978011460366526429570452581108864653456711558086068739077790682647927261794957850559831703817479118665 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1978011460366526429570452581108864653456711558086068739077790682647927261794957850559831703817479118665 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (659348536616005108827421792755878680644127576462946694421655956045268624169475827582483971238132338467 : Int) * 1978011460366526429570452581108864653456711558086068739077790682647927261794957850559831703817479118665 = (659348536616005108827421792755878680644127576462946694421655956045268624169475827582483971238132338467 : Int) * 1978011460366526429570452581108864653456711558086068739077790682647927261794957850559831703817479118665 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G006082P01LogY ^ 2) * q11EdgeS005G006082P01LogH2)) = q11EdgeS005G006082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G006082P01LogY ^ 2) 1 4 q11EdgeS005G006082P01LogH2 q11EdgeS005G006082P01LogH1 q11EdgeS005G006082P01LogH2_exact hBridge32
theorem q11EdgeS005G006082P01LogH0_exact : hsum (q11EdgeS005G006082P01LogY ^ 2) 0 6 = q11EdgeS005G006082P01LogH0 := by
  have hBridge1 : q11EdgeS005G006082P01LogY = N3.frac (11859414887) (2210882670439) := by simp only [q11EdgeS005G006082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2210882670439 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2210882670439 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4888002182447483884452721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (11859414887 : Int) * (11859414887 : Int) * (4888002182447483884452721 : Int) = (140645721461997222769 : Int) * 2210882670439 * 2210882670439 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082P01LogY * q11EdgeS005G006082P01LogY) = N3.frac (140645721461997222769) (4888002182447483884452721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P01LogY ^ 2) = (q11EdgeS005G006082P01LogY * q11EdgeS005G006082P01LogY) := pow_two q11EdgeS005G006082P01LogY
  have hBridge8 : (q11EdgeS005G006082P01LogY ^ 2) = N3.frac (140645721461997222769) (4888002182447483884452721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082P01LogH0 = N3.frac (9668617069728343229409278290697382237601456068501296865655827392009142296936009497025803399891127155915257261387493300448092588) (9668524335177715959277854175829095189993064583400633369071851083464133471865381581431032118284495840047837678923064058941137465) := by simp only [q11EdgeS005G006082P01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G006082P01LogH1 = N3.frac (659348536616005108827421792755878680644127576462946694421655956045268624169475827582483971238132338467) (1978011460366526429570452581108864653456711558086068739077790682647927261794957850559831703817479118665) := by simp only [q11EdgeS005G006082P01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4888002182447483884452721 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1978011460366526429570452581108864653456711558086068739077790682647927261794957850559831703817479118665 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9668524335177715959277854175829095189993064583400633369071851083464133471865381581431032118284495840047837678923064058941137465 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (140645721461997222769 : Int) * (659348536616005108827421792755878680644127576462946694421655956045268624169475827582483971238132338467 : Int) * (9668524335177715959277854175829095189993064583400633369071851083464133471865381581431032118284495840047837678923064058941137465 : Int) = (92734550627270131424114868287047608391485100663496583976308545008825070627915594771281606631315867419582464429241506955123 : Int) * 4888002182447483884452721 * 1978011460366526429570452581108864653456711558086068739077790682647927261794957850559831703817479118665 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G006082P01LogY ^ 2) * q11EdgeS005G006082P01LogH1) = N3.frac (92734550627270131424114868287047608391485100663496583976308545008825070627915594771281606631315867419582464429241506955123) (9668524335177715959277854175829095189993064583400633369071851083464133471865381581431032118284495840047837678923064058941137465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9668524335177715959277854175829095189993064583400633369071851083464133471865381581431032118284495840047837678923064058941137465 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (9668524335177715959277854175829095189993064583400633369071851083464133471865381581431032118284495840047837678923064058941137465 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 9668524335177715959277854175829095189993064583400633369071851083464133471865381581431032118284495840047837678923064058941137465 + (92734550627270131424114868287047608391485100663496583976308545008825070627915594771281606631315867419582464429241506955123 : Int) * 1) * (9668524335177715959277854175829095189993064583400633369071851083464133471865381581431032118284495840047837678923064058941137465 : Int) = (9668617069728343229409278290697382237601456068501296865655827392009142296936009497025803399891127155915257261387493300448092588 : Int) * 1 * 9668524335177715959277854175829095189993064583400633369071851083464133471865381581431032118284495840047837678923064058941137465 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G006082P01LogY ^ 2) * q11EdgeS005G006082P01LogH1)) = N3.frac (9668617069728343229409278290697382237601456068501296865655827392009142296936009497025803399891127155915257261387493300448092588) (9668524335177715959277854175829095189993064583400633369071851083464133471865381581431032118284495840047837678923064058941137465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9668524335177715959277854175829095189993064583400633369071851083464133471865381581431032118284495840047837678923064058941137465 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (9668524335177715959277854175829095189993064583400633369071851083464133471865381581431032118284495840047837678923064058941137465 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9668617069728343229409278290697382237601456068501296865655827392009142296936009497025803399891127155915257261387493300448092588 : Int) * 9668524335177715959277854175829095189993064583400633369071851083464133471865381581431032118284495840047837678923064058941137465 = (9668617069728343229409278290697382237601456068501296865655827392009142296936009497025803399891127155915257261387493300448092588 : Int) * 9668524335177715959277854175829095189993064583400633369071851083464133471865381581431032118284495840047837678923064058941137465 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G006082P01LogY ^ 2) * q11EdgeS005G006082P01LogH1)) = q11EdgeS005G006082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G006082P01LogY ^ 2) 0 5 q11EdgeS005G006082P01LogH1 q11EdgeS005G006082P01LogH0 q11EdgeS005G006082P01LogH1_exact hBridge32
theorem q11EdgeS005G006082P01LogP0_exact : (q11EdgeS005G006082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G006082P01LogP0 := by
  have hBridge1 : q11EdgeS005G006082P01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G006082P01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G006082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G006082P01LogP1_exact : (q11EdgeS005G006082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G006082P01LogP1 := by
  have hBridge1 : q11EdgeS005G006082P01LogP1 = N3.frac (140645721461997222769) (4888002182447483884452721) := by simp only [q11EdgeS005G006082P01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082P01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G006082P01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082P01LogY = N3.frac (11859414887) (2210882670439) := by simp only [q11EdgeS005G006082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2210882670439 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2210882670439 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4888002182447483884452721 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (11859414887 : Int) * (11859414887 : Int) * (4888002182447483884452721 : Int) = (140645721461997222769 : Int) * 2210882670439 * 2210882670439 := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082P01LogY * q11EdgeS005G006082P01LogY) = N3.frac (140645721461997222769) (4888002182447483884452721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P01LogY ^ 2) = (q11EdgeS005G006082P01LogY * q11EdgeS005G006082P01LogY) := pow_two q11EdgeS005G006082P01LogY
  have hBridge10 : (q11EdgeS005G006082P01LogY ^ 2) = N3.frac (140645721461997222769) (4888002182447483884452721) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4888002182447483884452721 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4888002182447483884452721 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (140645721461997222769 : Int) * (4888002182447483884452721 : Int) = (140645721461997222769 : Int) * 1 * 4888002182447483884452721 := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082P01LogP0 * (q11EdgeS005G006082P01LogY ^ 2)) = N3.frac (140645721461997222769) (4888002182447483884452721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4888002182447483884452721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4888002182447483884452721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (140645721461997222769 : Int) * 4888002182447483884452721 = (140645721461997222769 : Int) * 4888002182447483884452721 := by decide +kernel
  have hBridge19 : (q11EdgeS005G006082P01LogP0 * (q11EdgeS005G006082P01LogY ^ 2)) = q11EdgeS005G006082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P01LogY ^ 2) 0 q11EdgeS005G006082P01LogP0 q11EdgeS005G006082P01LogP1 q11EdgeS005G006082P01LogP0_exact hBridge19
theorem q11EdgeS005G006082P01LogP2_exact : (q11EdgeS005G006082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G006082P01LogP2 := by
  have hBridge1 : q11EdgeS005G006082P01LogP2 = N3.frac (19781218965565706206128676744269012027361) (23892565335611365531429714074519340159101684303841) := by simp only [q11EdgeS005G006082P01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082P01LogP1 = N3.frac (140645721461997222769) (4888002182447483884452721) := by simp only [q11EdgeS005G006082P01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082P01LogY = N3.frac (11859414887) (2210882670439) := by simp only [q11EdgeS005G006082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2210882670439 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2210882670439 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4888002182447483884452721 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (11859414887 : Int) * (11859414887 : Int) * (4888002182447483884452721 : Int) = (140645721461997222769 : Int) * 2210882670439 * 2210882670439 := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082P01LogY * q11EdgeS005G006082P01LogY) = N3.frac (140645721461997222769) (4888002182447483884452721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P01LogY ^ 2) = (q11EdgeS005G006082P01LogY * q11EdgeS005G006082P01LogY) := pow_two q11EdgeS005G006082P01LogY
  have hBridge10 : (q11EdgeS005G006082P01LogY ^ 2) = N3.frac (140645721461997222769) (4888002182447483884452721) := hBridge9.trans hBridge8
  have hInt11 : (4888002182447483884452721 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4888002182447483884452721 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (23892565335611365531429714074519340159101684303841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (140645721461997222769 : Int) * (140645721461997222769 : Int) * (23892565335611365531429714074519340159101684303841 : Int) = (19781218965565706206128676744269012027361 : Int) * 4888002182447483884452721 * 4888002182447483884452721 := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082P01LogP1 * (q11EdgeS005G006082P01LogY ^ 2)) = N3.frac (19781218965565706206128676744269012027361) (23892565335611365531429714074519340159101684303841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (23892565335611365531429714074519340159101684303841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (23892565335611365531429714074519340159101684303841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (19781218965565706206128676744269012027361 : Int) * 23892565335611365531429714074519340159101684303841 = (19781218965565706206128676744269012027361 : Int) * 23892565335611365531429714074519340159101684303841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G006082P01LogP1 * (q11EdgeS005G006082P01LogY ^ 2)) = q11EdgeS005G006082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P01LogY ^ 2) 1 q11EdgeS005G006082P01LogP1 q11EdgeS005G006082P01LogP2 q11EdgeS005G006082P01LogP1_exact hBridge19
theorem q11EdgeS005G006082P01LogP3_exact : (q11EdgeS005G006082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G006082P01LogP3 := by
  have hBridge1 : q11EdgeS005G006082P01LogP3 = N3.frac (2782143812809731147311969669693283917447099965949240240182609) (116786911504737454967547835409737850840719031390092428820455280418163201361) := by simp only [q11EdgeS005G006082P01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082P01LogP2 = N3.frac (19781218965565706206128676744269012027361) (23892565335611365531429714074519340159101684303841) := by simp only [q11EdgeS005G006082P01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082P01LogY = N3.frac (11859414887) (2210882670439) := by simp only [q11EdgeS005G006082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2210882670439 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2210882670439 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4888002182447483884452721 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (11859414887 : Int) * (11859414887 : Int) * (4888002182447483884452721 : Int) = (140645721461997222769 : Int) * 2210882670439 * 2210882670439 := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082P01LogY * q11EdgeS005G006082P01LogY) = N3.frac (140645721461997222769) (4888002182447483884452721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P01LogY ^ 2) = (q11EdgeS005G006082P01LogY * q11EdgeS005G006082P01LogY) := pow_two q11EdgeS005G006082P01LogY
  have hBridge10 : (q11EdgeS005G006082P01LogY ^ 2) = N3.frac (140645721461997222769) (4888002182447483884452721) := hBridge9.trans hBridge8
  have hInt11 : (23892565335611365531429714074519340159101684303841 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4888002182447483884452721 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (116786911504737454967547835409737850840719031390092428820455280418163201361 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (19781218965565706206128676744269012027361 : Int) * (140645721461997222769 : Int) * (116786911504737454967547835409737850840719031390092428820455280418163201361 : Int) = (2782143812809731147311969669693283917447099965949240240182609 : Int) * 23892565335611365531429714074519340159101684303841 * 4888002182447483884452721 := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082P01LogP2 * (q11EdgeS005G006082P01LogY ^ 2)) = N3.frac (2782143812809731147311969669693283917447099965949240240182609) (116786911504737454967547835409737850840719031390092428820455280418163201361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (116786911504737454967547835409737850840719031390092428820455280418163201361 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (116786911504737454967547835409737850840719031390092428820455280418163201361 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2782143812809731147311969669693283917447099965949240240182609 : Int) * 116786911504737454967547835409737850840719031390092428820455280418163201361 = (2782143812809731147311969669693283917447099965949240240182609 : Int) * 116786911504737454967547835409737850840719031390092428820455280418163201361 := by decide +kernel
  have hBridge19 : (q11EdgeS005G006082P01LogP2 * (q11EdgeS005G006082P01LogY ^ 2)) = q11EdgeS005G006082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P01LogY ^ 2) 2 q11EdgeS005G006082P01LogP2 q11EdgeS005G006082P01LogP3 q11EdgeS005G006082P01LogP2_exact hBridge19
theorem q11EdgeS005G006082P01LogP4_exact : (q11EdgeS005G006082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G006082P01LogP4 := by
  have hBridge1 : q11EdgeS005G006082P01LogP4 = N3.frac (391296623763656387891901582799829772456511291981979191724359672256032875412624321) (570854678316457844031876646784665123652730608394247832345682736694928502682527518199085628807353281) := by simp only [q11EdgeS005G006082P01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082P01LogP3 = N3.frac (2782143812809731147311969669693283917447099965949240240182609) (116786911504737454967547835409737850840719031390092428820455280418163201361) := by simp only [q11EdgeS005G006082P01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082P01LogY = N3.frac (11859414887) (2210882670439) := by simp only [q11EdgeS005G006082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2210882670439 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2210882670439 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4888002182447483884452721 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (11859414887 : Int) * (11859414887 : Int) * (4888002182447483884452721 : Int) = (140645721461997222769 : Int) * 2210882670439 * 2210882670439 := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082P01LogY * q11EdgeS005G006082P01LogY) = N3.frac (140645721461997222769) (4888002182447483884452721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P01LogY ^ 2) = (q11EdgeS005G006082P01LogY * q11EdgeS005G006082P01LogY) := pow_two q11EdgeS005G006082P01LogY
  have hBridge10 : (q11EdgeS005G006082P01LogY ^ 2) = N3.frac (140645721461997222769) (4888002182447483884452721) := hBridge9.trans hBridge8
  have hInt11 : (116786911504737454967547835409737850840719031390092428820455280418163201361 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4888002182447483884452721 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (570854678316457844031876646784665123652730608394247832345682736694928502682527518199085628807353281 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2782143812809731147311969669693283917447099965949240240182609 : Int) * (140645721461997222769 : Int) * (570854678316457844031876646784665123652730608394247832345682736694928502682527518199085628807353281 : Int) = (391296623763656387891901582799829772456511291981979191724359672256032875412624321 : Int) * 116786911504737454967547835409737850840719031390092428820455280418163201361 * 4888002182447483884452721 := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082P01LogP3 * (q11EdgeS005G006082P01LogY ^ 2)) = N3.frac (391296623763656387891901582799829772456511291981979191724359672256032875412624321) (570854678316457844031876646784665123652730608394247832345682736694928502682527518199085628807353281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (570854678316457844031876646784665123652730608394247832345682736694928502682527518199085628807353281 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (570854678316457844031876646784665123652730608394247832345682736694928502682527518199085628807353281 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (391296623763656387891901582799829772456511291981979191724359672256032875412624321 : Int) * 570854678316457844031876646784665123652730608394247832345682736694928502682527518199085628807353281 = (391296623763656387891901582799829772456511291981979191724359672256032875412624321 : Int) * 570854678316457844031876646784665123652730608394247832345682736694928502682527518199085628807353281 := by decide +kernel
  have hBridge19 : (q11EdgeS005G006082P01LogP3 * (q11EdgeS005G006082P01LogY ^ 2)) = q11EdgeS005G006082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P01LogY ^ 2) 3 q11EdgeS005G006082P01LogP3 q11EdgeS005G006082P01LogP4 q11EdgeS005G006082P01LogP3_exact hBridge19
theorem q11EdgeS005G006082P01LogP5_exact : (q11EdgeS005G006082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G006082P01LogP5 := by
  have hBridge1 : q11EdgeS005G006082P01LogP5 = N3.frac (55034195954883139729007707616787986864208625926316410153432243540374997109261969275374262223944364849) (2790338913471202297049885765030041901873900312669735460049596272284021204001553125954121823458728958166764120901317188727601) := by simp only [q11EdgeS005G006082P01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082P01LogP4 = N3.frac (391296623763656387891901582799829772456511291981979191724359672256032875412624321) (570854678316457844031876646784665123652730608394247832345682736694928502682527518199085628807353281) := by simp only [q11EdgeS005G006082P01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082P01LogY = N3.frac (11859414887) (2210882670439) := by simp only [q11EdgeS005G006082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2210882670439 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2210882670439 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4888002182447483884452721 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (11859414887 : Int) * (11859414887 : Int) * (4888002182447483884452721 : Int) = (140645721461997222769 : Int) * 2210882670439 * 2210882670439 := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082P01LogY * q11EdgeS005G006082P01LogY) = N3.frac (140645721461997222769) (4888002182447483884452721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P01LogY ^ 2) = (q11EdgeS005G006082P01LogY * q11EdgeS005G006082P01LogY) := pow_two q11EdgeS005G006082P01LogY
  have hBridge10 : (q11EdgeS005G006082P01LogY ^ 2) = N3.frac (140645721461997222769) (4888002182447483884452721) := hBridge9.trans hBridge8
  have hInt11 : (570854678316457844031876646784665123652730608394247832345682736694928502682527518199085628807353281 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4888002182447483884452721 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2790338913471202297049885765030041901873900312669735460049596272284021204001553125954121823458728958166764120901317188727601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (391296623763656387891901582799829772456511291981979191724359672256032875412624321 : Int) * (140645721461997222769 : Int) * (2790338913471202297049885765030041901873900312669735460049596272284021204001553125954121823458728958166764120901317188727601 : Int) = (55034195954883139729007707616787986864208625926316410153432243540374997109261969275374262223944364849 : Int) * 570854678316457844031876646784665123652730608394247832345682736694928502682527518199085628807353281 * 4888002182447483884452721 := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082P01LogP4 * (q11EdgeS005G006082P01LogY ^ 2)) = N3.frac (55034195954883139729007707616787986864208625926316410153432243540374997109261969275374262223944364849) (2790338913471202297049885765030041901873900312669735460049596272284021204001553125954121823458728958166764120901317188727601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2790338913471202297049885765030041901873900312669735460049596272284021204001553125954121823458728958166764120901317188727601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2790338913471202297049885765030041901873900312669735460049596272284021204001553125954121823458728958166764120901317188727601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (55034195954883139729007707616787986864208625926316410153432243540374997109261969275374262223944364849 : Int) * 2790338913471202297049885765030041901873900312669735460049596272284021204001553125954121823458728958166764120901317188727601 = (55034195954883139729007707616787986864208625926316410153432243540374997109261969275374262223944364849 : Int) * 2790338913471202297049885765030041901873900312669735460049596272284021204001553125954121823458728958166764120901317188727601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G006082P01LogP4 * (q11EdgeS005G006082P01LogY ^ 2)) = q11EdgeS005G006082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P01LogY ^ 2) 4 q11EdgeS005G006082P01LogP4 q11EdgeS005G006082P01LogP5 q11EdgeS005G006082P01LogP4_exact hBridge19
theorem q11EdgeS005G006082P01LogP6_exact : (q11EdgeS005G006082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G006082P01LogP6 := by
  have hBridge1 : q11EdgeS005G006082P01LogP6 = N3.frac (7740324195155468346410978231064866303806368939372902685132990038619243767675154231900293707824435188599307222005666046881) (13639182698815377718082932331596784910925730477543594564085722063511037248656547444542334003291164706571280076786746586377602107531735132480232252321) := by simp only [q11EdgeS005G006082P01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082P01LogP5 = N3.frac (55034195954883139729007707616787986864208625926316410153432243540374997109261969275374262223944364849) (2790338913471202297049885765030041901873900312669735460049596272284021204001553125954121823458728958166764120901317188727601) := by simp only [q11EdgeS005G006082P01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082P01LogY = N3.frac (11859414887) (2210882670439) := by simp only [q11EdgeS005G006082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2210882670439 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2210882670439 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4888002182447483884452721 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (11859414887 : Int) * (11859414887 : Int) * (4888002182447483884452721 : Int) = (140645721461997222769 : Int) * 2210882670439 * 2210882670439 := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082P01LogY * q11EdgeS005G006082P01LogY) = N3.frac (140645721461997222769) (4888002182447483884452721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P01LogY ^ 2) = (q11EdgeS005G006082P01LogY * q11EdgeS005G006082P01LogY) := pow_two q11EdgeS005G006082P01LogY
  have hBridge10 : (q11EdgeS005G006082P01LogY ^ 2) = N3.frac (140645721461997222769) (4888002182447483884452721) := hBridge9.trans hBridge8
  have hInt11 : (2790338913471202297049885765030041901873900312669735460049596272284021204001553125954121823458728958166764120901317188727601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4888002182447483884452721 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (13639182698815377718082932331596784910925730477543594564085722063511037248656547444542334003291164706571280076786746586377602107531735132480232252321 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (55034195954883139729007707616787986864208625926316410153432243540374997109261969275374262223944364849 : Int) * (140645721461997222769 : Int) * (13639182698815377718082932331596784910925730477543594564085722063511037248656547444542334003291164706571280076786746586377602107531735132480232252321 : Int) = (7740324195155468346410978231064866303806368939372902685132990038619243767675154231900293707824435188599307222005666046881 : Int) * 2790338913471202297049885765030041901873900312669735460049596272284021204001553125954121823458728958166764120901317188727601 * 4888002182447483884452721 := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082P01LogP5 * (q11EdgeS005G006082P01LogY ^ 2)) = N3.frac (7740324195155468346410978231064866303806368939372902685132990038619243767675154231900293707824435188599307222005666046881) (13639182698815377718082932331596784910925730477543594564085722063511037248656547444542334003291164706571280076786746586377602107531735132480232252321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13639182698815377718082932331596784910925730477543594564085722063511037248656547444542334003291164706571280076786746586377602107531735132480232252321 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (13639182698815377718082932331596784910925730477543594564085722063511037248656547444542334003291164706571280076786746586377602107531735132480232252321 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (7740324195155468346410978231064866303806368939372902685132990038619243767675154231900293707824435188599307222005666046881 : Int) * 13639182698815377718082932331596784910925730477543594564085722063511037248656547444542334003291164706571280076786746586377602107531735132480232252321 = (7740324195155468346410978231064866303806368939372902685132990038619243767675154231900293707824435188599307222005666046881 : Int) * 13639182698815377718082932331596784910925730477543594564085722063511037248656547444542334003291164706571280076786746586377602107531735132480232252321 := by decide +kernel
  have hBridge19 : (q11EdgeS005G006082P01LogP5 * (q11EdgeS005G006082P01LogY ^ 2)) = q11EdgeS005G006082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P01LogY ^ 2) 5 q11EdgeS005G006082P01LogP5 q11EdgeS005G006082P01LogP6 q11EdgeS005G006082P01LogP5_exact hBridge19
def q11EdgeS005G006082P01LogPositive : QI := ⟨((193479824405 : Rat) / 274877906944), ((386959648811 : Rat) / 549755813888)⟩
theorem q11EdgeS005G006082P01LogPositive_exact : logPos q11EdgeS005G006082P01LogArgument q11EdgeS005G006082P01LogK = q11EdgeS005G006082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G006082P01LogArgument q11EdgeS005G006082P01LogK q11EdgeS005G006082P01LogDown q11EdgeS005G006082P01LogUp q11EdgeS005G006082P01LogY q11EdgeS005G006082P01LogH0 q11EdgeS005G006082P01LogP6 q11EdgeS005G006082P01LogPositive
    q11EdgeS005G006082P01LogDown_exact q11EdgeS005G006082P01LogUp_exact q11EdgeS005G006082P01LogY_exact q11EdgeS005G006082P01LogH0_exact q11EdgeS005G006082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082P01LogDown = N3.frac (1111371042663) (1099511627776) := by simp only [q11EdgeS005G006082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G006082P01LogUp = N3.frac (138921380333) (137438953472) := by simp only [q11EdgeS005G006082P01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G006082P01LogY = N3.frac (11859414887) (2210882670439) := by simp only [q11EdgeS005G006082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G006082P01LogH0 = N3.frac (9668617069728343229409278290697382237601456068501296865655827392009142296936009497025803399891127155915257261387493300448092588) (9668524335177715959277854175829095189993064583400633369071851083464133471865381581431032118284495840047837678923064058941137465) := by simp only [q11EdgeS005G006082P01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G006082P01LogP6 = N3.frac (7740324195155468346410978231064866303806368939372902685132990038619243767675154231900293707824435188599307222005666046881) (13639182698815377718082932331596784910925730477543594564085722063511037248656547444542334003291164706571280076786746586377602107531735132480232252321) := by simp only [q11EdgeS005G006082P01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1111371042663 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G006082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2210882670439 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2210882670439 ≤ (11859414887 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G006082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2210882670439 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (9668524335177715959277854175829095189993064583400633369071851083464133471865381581431032118284495840047837678923064058941137465 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (21375972901362165767692850818250657420524996696038185334817547594274118885154859305471965224776805082375749969085027332260044493331390897135 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11859414887 : Int) * (9668617069728343229409278290697382237601456068501296865655827392009142296936009497025803399891127155915257261387493300448092588 : Int) * (21375972901362165767692850818250657420524996696038185334817547594274118885154859305471965224776805082375749969085027332260044493331390897135 : Int) = (114664141213438630740702051176622448520540079271660771827365158391095606996384285515401195063804047572071372076133688322946873008881557556 : Int) * 2210882670439 * 9668524335177715959277854175829095189993064583400633369071851083464133471865381581431032118284495840047837678923064058941137465 := by decide +kernel
  have hBridge21 : (q11EdgeS005G006082P01LogY * q11EdgeS005G006082P01LogH0) = N3.frac (114664141213438630740702051176622448520540079271660771827365158391095606996384285515401195063804047572071372076133688322946873008881557556) (21375972901362165767692850818250657420524996696038185334817547594274118885154859305471965224776805082375749969085027332260044493331390897135) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (21375972901362165767692850818250657420524996696038185334817547594274118885154859305471965224776805082375749969085027332260044493331390897135 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (21375972901362165767692850818250657420524996696038185334817547594274118885154859305471965224776805082375749969085027332260044493331390897135 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (114664141213438630740702051176622448520540079271660771827365158391095606996384285515401195063804047572071372076133688322946873008881557556 : Int) * (21375972901362165767692850818250657420524996696038185334817547594274118885154859305471965224776805082375749969085027332260044493331390897135 : Int) = (229328282426877261481404102353244897041080158543321543654730316782191213992768571030802390127608095144142744152267376645893746017763115112 : Int) * 1 * 21375972901362165767692850818250657420524996696038185334817547594274118885154859305471965224776805082375749969085027332260044493331390897135 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G006082P01LogY * q11EdgeS005G006082P01LogH0)) = N3.frac (229328282426877261481404102353244897041080158543321543654730316782191213992768571030802390127608095144142744152267376645893746017763115112) (21375972901362165767692850818250657420524996696038185334817547594274118885154859305471965224776805082375749969085027332260044493331390897135) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2210882670439 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (13639182698815377718082932331596784910925730477543594564085722063511037248656547444542334003291164706571280076786746586377602107531735132480232252321 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (30154632667762349331193651532948432480854179745788353070884965318286823592660586879331656657382243641318899547668879267213280327117157004637131327390388135838919 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11859414887 : Int) * (7740324195155468346410978231064866303806368939372902685132990038619243767675154231900293707824435188599307222005666046881 : Int) * (30154632667762349331193651532948432480854179745788353070884965318286823592660586879331656657382243641318899547668879267213280327117157004637131327390388135838919 : Int) = (91795715990233054586883628253723601306025916565013402548468455638823764463048693477819393498245535058041276746540609914730971317447 : Int) * 2210882670439 * 13639182698815377718082932331596784910925730477543594564085722063511037248656547444542334003291164706571280076786746586377602107531735132480232252321 := by decide +kernel
  have hBridge31 : (q11EdgeS005G006082P01LogY * q11EdgeS005G006082P01LogP6) = N3.frac (91795715990233054586883628253723601306025916565013402548468455638823764463048693477819393498245535058041276746540609914730971317447) (30154632667762349331193651532948432480854179745788353070884965318286823592660586879331656657382243641318899547668879267213280327117157004637131327390388135838919) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2210882670439 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2210882670439 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (4888002182447483884452721 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (11859414887 : Int) * (11859414887 : Int) * (4888002182447483884452721 : Int) = (140645721461997222769 : Int) * 2210882670439 * 2210882670439 := by decide +kernel
  have hBridge36 : (q11EdgeS005G006082P01LogY * q11EdgeS005G006082P01LogY) = N3.frac (140645721461997222769) (4888002182447483884452721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G006082P01LogY ^ 2) = (q11EdgeS005G006082P01LogY * q11EdgeS005G006082P01LogY) := pow_two q11EdgeS005G006082P01LogY
  have hBridge38 : (q11EdgeS005G006082P01LogY ^ 2) = N3.frac (140645721461997222769) (4888002182447483884452721) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (4888002182447483884452721 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4888002182447483884452721 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 4888002182447483884452721 - (140645721461997222769 : Int) * 1) * (4888002182447483884452721 : Int) = (4887861536726021887229952 : Int) * 1 * 4888002182447483884452721 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G006082P01LogY ^ 2)) = N3.frac (4887861536726021887229952) (4888002182447483884452721) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (30154632667762349331193651532948432480854179745788353070884965318286823592660586879331656657382243641318899547668879267213280327117157004637131327390388135838919 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (4888002182447483884452721 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (30153765008561580446979817938930653720803881976303207934310229507933372305413797718721235952257874624016295613318730888531121238876816089566226893553568713801728 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (4887861536726021887229952 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (91795715990233054586883628253723601306025916565013402548468455638823764463048693477819393498245535058041276746540609914730971317447 : Int) * 4888002182447483884452721 * (30153765008561580446979817938930653720803881976303207934310229507933372305413797718721235952257874624016295613318730888531121238876816089566226893553568713801728 : Int) = (91795715990233054586883628253723601306025916565013402548468455638823764463048693477819393498245535058041276746540609914730971317447 : Int) * 30154632667762349331193651532948432480854179745788353070884965318286823592660586879331656657382243641318899547668879267213280327117157004637131327390388135838919 * (4887861536726021887229952 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G006082P01LogY * q11EdgeS005G006082P01LogP6) / ((1 : Rat) - (q11EdgeS005G006082P01LogY ^ 2))) = N3.frac (91795715990233054586883628253723601306025916565013402548468455638823764463048693477819393498245535058041276746540609914730971317447) (30153765008561580446979817938930653720803881976303207934310229507933372305413797718721235952257874624016295613318730888531121238876816089566226893553568713801728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (30153765008561580446979817938930653720803881976303207934310229507933372305413797718721235952257874624016295613318730888531121238876816089566226893553568713801728 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (15076882504280790223489908969465326860401940988151603967155114753966686152706898859360617976128937312008147806659365444265560619438408044783113446776784356900864 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (91795715990233054586883628253723601306025916565013402548468455638823764463048693477819393498245535058041276746540609914730971317447 : Int) * (15076882504280790223489908969465326860401940988151603967155114753966686152706898859360617976128937312008147806659365444265560619438408044783113446776784356900864 : Int) = (91795715990233054586883628253723601306025916565013402548468455638823764463048693477819393498245535058041276746540609914730971317447 : Int) * 1 * 30153765008561580446979817938930653720803881976303207934310229507933372305413797718721235952257874624016295613318730888531121238876816089566226893553568713801728 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G006082P01LogY * q11EdgeS005G006082P01LogP6) / ((1 : Rat) - (q11EdgeS005G006082P01LogY ^ 2)))) = N3.frac (91795715990233054586883628253723601306025916565013402548468455638823764463048693477819393498245535058041276746540609914730971317447) (15076882504280790223489908969465326860401940988151603967155114753966686152706898859360617976128937312008147806659365444265560619438408044783113446776784356900864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS005G006082P01LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G006082P01LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS005G006082P01LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G006082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((138921380333 : Int) * 1099511627776 - (1111371042663 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G006082P01LogUp - q11EdgeS005G006082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1111371042663 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1111371042663 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1111371042663 : Int) = (1 : Int) * 1099511627776 * (1111371042663 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G006082P01LogUp - q11EdgeS005G006082P01LogDown) / q11EdgeS005G006082P01LogDown) = N3.frac (1) (1111371042663) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (21375972901362165767692850818250657420524996696038185334817547594274118885154859305471965224776805082375749969085027332260044493331390897135 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (15076882504280790223489908969465326860401940988151603967155114753966686152706898859360617976128937312008147806659365444265560619438408044783113446776784356900864 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (829228537735443462291944993320592977322106754348338218193531311468167738398879437264833988687091552160448129366265099434605834069112442463071239572723139629547520 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((229328282426877261481404102353244897041080158543321543654730316782191213992768571030802390127608095144142744152267376645893746017763115112 : Int) * 15076882504280790223489908969465326860401940988151603967155114753966686152706898859360617976128937312008147806659365444265560619438408044783113446776784356900864 - (91795715990233054586883628253723601306025916565013402548468455638823764463048693477819393498245535058041276746540609914730971317447 : Int) * 21375972901362165767692850818250657420524996696038185334817547594274118885154859305471965224776805082375749969085027332260044493331390897135) * (829228537735443462291944993320592977322106754348338218193531311468167738398879437264833988687091552160448129366265099434605834069112442463071239572723139629547520 : Int) = (8896229293315678185640748862124088944883148312831735896032290204693033171029066506450837719672181405226885081600936740901749714089247232871034733014313404447039 : Int) * 21375972901362165767692850818250657420524996696038185334817547594274118885154859305471965224776805082375749969085027332260044493331390897135 * 15076882504280790223489908969465326860401940988151603967155114753966686152706898859360617976128937312008147806659365444265560619438408044783113446776784356900864 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G006082P01LogY * q11EdgeS005G006082P01LogH0)) - ((2 : Rat) * ((q11EdgeS005G006082P01LogY * q11EdgeS005G006082P01LogP6) / ((1 : Rat) - (q11EdgeS005G006082P01LogY ^ 2))))) = N3.frac (8896229293315678185640748862124088944883148312831735896032290204693033171029066506450837719672181405226885081600936740901749714089247232871034733014313404447039) (829228537735443462291944993320592977322106754348338218193531311468167738398879437264833988687091552160448129366265099434605834069112442463071239572723139629547520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G006082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (829228537735443462291944993320592977322106754348338218193531311468167738398879437264833988687091552160448129366265099434605834069112442463071239572723139629547520 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (79081395886940332631296634037074372989855456766923734492638713023010991897476142622455023640355258194012463509203443473301490218077892538363574940941156352000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((8896229293315678185640748862124088944883148312831735896032290204693033171029066506450837719672181405226885081600936740901749714089247232871034733014313404447039 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 829228537735443462291944993320592977322106754348338218193531311468167738398879437264833988687091552160448129366265099434605834069112442463071239572723139629547520) * (79081395886940332631296634037074372989855456766923734492638713023010991897476142622455023640355258194012463509203443473301490218077892538363574940941156352000000000000000000000 : Int) = (55663457132767155672303972976511464917673953028953498855685145070714808444701294749295719987069883456763855958594484345797589610595807775909771474790649165923723264421108326159 : Int) * 829228537735443462291944993320592977322106754348338218193531311468167738398879437264833988687091552160448129366265099434605834069112442463071239572723139629547520 * 1000000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G006082P01LogY * q11EdgeS005G006082P01LogH0)) - ((2 : Rat) * ((q11EdgeS005G006082P01LogY * q11EdgeS005G006082P01LogP6) / ((1 : Rat) - (q11EdgeS005G006082P01LogY ^ 2))))) + ((q11EdgeS005G006082P01LogK : Rat) * L2.lo)) = N3.frac (55663457132767155672303972976511464917673953028953498855685145070714808444701294749295719987069883456763855958594484345797589610595807775909771474790649165923723264421108326159) (79081395886940332631296634037074372989855456766923734492638713023010991897476142622455023640355258194012463509203443473301490218077892538363574940941156352000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (21375972901362165767692850818250657420524996696038185334817547594274118885154859305471965224776805082375749969085027332260044493331390897135 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (15076882504280790223489908969465326860401940988151603967155114753966686152706898859360617976128937312008147806659365444265560619438408044783113446776784356900864 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (829228537735443462291944993320592977322106754348338218193531311468167738398879437264833988687091552160448129366265099434605834069112442463071239572723139629547520 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((229328282426877261481404102353244897041080158543321543654730316782191213992768571030802390127608095144142744152267376645893746017763115112 : Int) * 15076882504280790223489908969465326860401940988151603967155114753966686152706898859360617976128937312008147806659365444265560619438408044783113446776784356900864 + (91795715990233054586883628253723601306025916565013402548468455638823764463048693477819393498245535058041276746540609914730971317447 : Int) * 21375972901362165767692850818250657420524996696038185334817547594274118885154859305471965224776805082375749969085027332260044493331390897135) * (829228537735443462291944993320592977322106754348338218193531311468167738398879437264833988687091552160448129366265099434605834069112442463071239572723139629547520 : Int) = (8896229293315678185640748872221617703808784317388935003941886348355883993180540786782367839942795496162241364161070025708758570473787674990501823634720249366209 : Int) * 21375972901362165767692850818250657420524996696038185334817547594274118885154859305471965224776805082375749969085027332260044493331390897135 * 15076882504280790223489908969465326860401940988151603967155114753966686152706898859360617976128937312008147806659365444265560619438408044783113446776784356900864 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G006082P01LogY * q11EdgeS005G006082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G006082P01LogY * q11EdgeS005G006082P01LogP6) / ((1 : Rat) - (q11EdgeS005G006082P01LogY ^ 2))))) = N3.frac (8896229293315678185640748872221617703808784317388935003941886348355883993180540786782367839942795496162241364161070025708758570473787674990501823634720249366209) (829228537735443462291944993320592977322106754348338218193531311468167738398879437264833988687091552160448129366265099434605834069112442463071239572723139629547520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (829228537735443462291944993320592977322106754348338218193531311468167738398879437264833988687091552160448129366265099434605834069112442463071239572723139629547520 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1111371042663 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (118461219676491923184563570474370425331729536335476888313361615924023962628411348180690569812441650308635447052323585633515119152730348923295891367531877089935360 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((8896229293315678185640748872221617703808784317388935003941886348355883993180540786782367839942795496162241364161070025708758570473787674990501823634720249366209 : Int) * 1111371042663 + (1 : Int) * 829228537735443462291944993320592977322106754348338218193531311468167738398879437264833988687091552160448129366265099434605834069112442463071239572723139629547520) * (118461219676491923184563570474370425331729536335476888313361615924023962628411348180690569812441650308635447052323585633515119152730348923295891367531877089935360 : Int) = (1270889899151687045840163128552914597483670838398979705641394045446479633145286730413647839977296142572964234256169326202282789339532898321949162026307213967607 : Int) * 829228537735443462291944993320592977322106754348338218193531311468167738398879437264833988687091552160448129366265099434605834069112442463071239572723139629547520 * 1111371042663 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G006082P01LogY * q11EdgeS005G006082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G006082P01LogY * q11EdgeS005G006082P01LogP6) / ((1 : Rat) - (q11EdgeS005G006082P01LogY ^ 2))))) + ((q11EdgeS005G006082P01LogUp - q11EdgeS005G006082P01LogDown) / q11EdgeS005G006082P01LogDown)) = N3.frac (1270889899151687045840163128552914597483670838398979705641394045446479633145286730413647839977296142572964234256169326202282789339532898321949162026307213967607) (118461219676491923184563570474370425331729536335476888313361615924023962628411348180690569812441650308635447052323585633515119152730348923295891367531877089935360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G006082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (118461219676491923184563570474370425331729536335476888313361615924023962628411348180690569812441650308635447052323585633515119152730348923295891367531877089935360 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (11297342269562904661613804862439196141407922395274819213234101860430141699639448946065003377193608313430351929886206210471641459725413219766224991563022336000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((1270889899151687045840163128552914597483670838398979705641394045446479633145286730413647839977296142572964234256169326202282789339532898321949162026307213967607 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 118461219676491923184563570474370425331729536335476888313361615924023962628411348180690569812441650308635447052323585633515119152730348923295891367531877089935360) * (11297342269562904661613804862439196141407922395274819213234101860430141699639448946065003377193608313430351929886206210471641459725413219766224991563022336000000000000000000000 : Int) = (7951922447548330326059719211764561994756198913876140528839229061187732863784415658518763320244185204991543208575535369170941096385613107669569568289889566337934517134380394823 : Int) * 118461219676491923184563570474370425331729536335476888313361615924023962628411348180690569812441650308635447052323585633515119152730348923295891367531877089935360 * 500000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G006082P01LogY * q11EdgeS005G006082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G006082P01LogY * q11EdgeS005G006082P01LogP6) / ((1 : Rat) - (q11EdgeS005G006082P01LogY ^ 2))))) + ((q11EdgeS005G006082P01LogUp - q11EdgeS005G006082P01LogDown) / q11EdgeS005G006082P01LogDown)) + ((q11EdgeS005G006082P01LogK : Rat) * L2.hi)) = N3.frac (7951922447548330326059719211764561994756198913876140528839229061187732863784415658518763320244185204991543208575535369170941096385613107669569568289889566337934517134380394823) (11297342269562904661613804862439196141407922395274819213234101860430141699639448946065003377193608313430351929886206210471641459725413219766224991563022336000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (79081395886940332631296634037074372989855456766923734492638713023010991897476142622455023640355258194012463509203443473301490218077892538363574940941156352000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (773919297620 : Int) * 79081395886940332631296634037074372989855456766923734492638713023010991897476142622455023640355258194012463509203443473301490218077892538363574940941156352000000000000000000000 ≤ (55663457132767155672303972976511464917673953028953498855685145070714808444701294749295719987069883456763855958594484345797589610595807775909771474790649165923723264421108326159 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (55663457132767155672303972976511464917673953028953498855685145070714808444701294749295719987069883456763855958594484345797589610595807775909771474790649165923723264421108326159 : Int) * 1099511627776 < ((773919297620 : Int)+1) * 79081395886940332631296634037074372989855456766923734492638713023010991897476142622455023640355258194012463509203443473301490218077892538363574940941156352000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G006082P01LogY * q11EdgeS005G006082P01LogH0)) - ((2 : Rat) * ((q11EdgeS005G006082P01LogY * q11EdgeS005G006082P01LogP6) / ((1 : Rat) - (q11EdgeS005G006082P01LogY ^ 2))))) + ((q11EdgeS005G006082P01LogK : Rat) * L2.lo))) = N3.frac (773919297620) 1099511627776 := root129_rdn_cert (773919297620 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (11297342269562904661613804862439196141407922395274819213234101860430141699639448946065003377193608313430351929886206210471641459725413219766224991563022336000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((773919297622 : Int)-1) * 11297342269562904661613804862439196141407922395274819213234101860430141699639448946065003377193608313430351929886206210471641459725413219766224991563022336000000000000000000000 < (7951922447548330326059719211764561994756198913876140528839229061187732863784415658518763320244185204991543208575535369170941096385613107669569568289889566337934517134380394823 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (7951922447548330326059719211764561994756198913876140528839229061187732863784415658518763320244185204991543208575535369170941096385613107669569568289889566337934517134380394823 : Int) * 1099511627776 ≤ (773919297622 : Int) * 11297342269562904661613804862439196141407922395274819213234101860430141699639448946065003377193608313430351929886206210471641459725413219766224991563022336000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G006082P01LogY * q11EdgeS005G006082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G006082P01LogY * q11EdgeS005G006082P01LogP6) / ((1 : Rat) - (q11EdgeS005G006082P01LogY ^ 2))))) + ((q11EdgeS005G006082P01LogUp - q11EdgeS005G006082P01LogDown) / q11EdgeS005G006082P01LogDown)) + ((q11EdgeS005G006082P01LogK : Rat) * L2.hi))) = N3.frac (773919297622) 1099511627776 := root129_rup_cert (773919297622 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G006082P01LogPositive.lo = N3.frac (193479824405) (274877906944) := by simp only [q11EdgeS005G006082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G006082P01LogPositive.hi = N3.frac (386959648811) (549755813888) := by simp only [q11EdgeS005G006082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (773919297620 : Int) * 274877906944 = (193479824405 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G006082P01LogY * q11EdgeS005G006082P01LogH0)) - ((2 : Rat) * ((q11EdgeS005G006082P01LogY * q11EdgeS005G006082P01LogP6) / ((1 : Rat) - (q11EdgeS005G006082P01LogY ^ 2))))) + ((q11EdgeS005G006082P01LogK : Rat) * L2.lo))) = q11EdgeS005G006082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (773919297622 : Int) * 549755813888 = (386959648811 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G006082P01LogY * q11EdgeS005G006082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G006082P01LogY * q11EdgeS005G006082P01LogP6) / ((1 : Rat) - (q11EdgeS005G006082P01LogY ^ 2))))) + ((q11EdgeS005G006082P01LogUp - q11EdgeS005G006082P01LogDown) / q11EdgeS005G006082P01LogDown)) + ((q11EdgeS005G006082P01LogK : Rat) * L2.hi))) = q11EdgeS005G006082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G006082P01LogValue : QI := ⟨((193479824405 : Rat) / 274877906944), ((386959648811 : Rat) / 549755813888)⟩
theorem q11EdgeS005G006082P01LogValue_exact : logI q11EdgeS005G006082P01LogArgument = q11EdgeS005G006082P01LogValue := by
  refine q11LogI082_exact q11EdgeS005G006082P01LogArgument q11EdgeS005G006082P01LogK q11EdgeS005G006082P01LogPositive q11EdgeS005G006082P01LogValue q11EdgeS005G006082P01LogK_exact q11EdgeS005G006082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082P01LogArgument = N3.frac (43850335316776232685335862572621305640439329) (21691204697533727714610981159686259006250000) := by simp only [q11EdgeS005G006082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (21691204697533727714610981159686259006250000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 21691204697533727714610981159686259006250000 < (43850335316776232685335862572621305640439329 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G006082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G006082P01LogPositive.lo = N3.frac (193479824405) (274877906944) := by simp only [q11EdgeS005G006082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G006082P01LogPositive.hi = N3.frac (386959648811) (549755813888) := by simp only [q11EdgeS005G006082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G006082P01LogValue.lo = N3.frac (193479824405) (274877906944) := by simp only [q11EdgeS005G006082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G006082P01LogValue.hi = N3.frac (386959648811) (549755813888) := by simp only [q11EdgeS005G006082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (193479824405 : Int) * 274877906944 = (193479824405 : Int) * 274877906944 := by decide +kernel
  have hBridge16 : q11EdgeS005G006082P01LogPositive.lo = q11EdgeS005G006082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (386959648811 : Int) * 549755813888 = (386959648811 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G006082P01LogPositive.hi = q11EdgeS005G006082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G006082P01AtanMagnitude : Rat := ((3945443108717132947823 : Rat) / 5318252907925000000000)
def q11EdgeS005G006082P01AtanReduced : Rat := ((3945443108717132947823 : Rat) / 5318252907925000000000)
def q11EdgeS005G006082P01AtanRatio : Rat := ((-172986288906468208708 : Rat) / 33109340957851398843469)
def q11EdgeS005G006082P01AtanDown : Rat := ((-2872307793 : Rat) / 549755813888)
def q11EdgeS005G006082P01AtanUp : Rat := ((-5744615585 : Rat) / 1099511627776)
def q11EdgeS005G006082P01AtanIndex : Nat := 3
theorem q11EdgeS005G006082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G006082P01AtanArgument = q11EdgeS005G006082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS005G006082P01AtanArgument = N3.frac (3945443108717132947823) (5318252907925000000000) := by simp only [q11EdgeS005G006082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (5318252907925000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 5318252907925000000000 ≤ (3945443108717132947823 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G006082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G006082P01AtanMagnitude = N3.frac (3945443108717132947823) (5318252907925000000000) := by simp only [q11EdgeS005G006082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (5318252907925000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (5318252907925000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3945443108717132947823 : Int) * 5318252907925000000000 = (3945443108717132947823 : Int) * 5318252907925000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G006082P01AtanArgument = q11EdgeS005G006082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G006082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS005G006082P01AtanMagnitude = q11EdgeS005G006082P01AtanReduced := by
  have hBridge1 : q11EdgeS005G006082P01AtanMagnitude = N3.frac (3945443108717132947823) (5318252907925000000000) := by simp only [q11EdgeS005G006082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (5318252907925000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (3945443108717132947823 : Int) * 1 ≤ (1 : Int) * 5318252907925000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G006082P01AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G006082P01AtanReduced = N3.frac (3945443108717132947823) (5318252907925000000000) := by simp only [q11EdgeS005G006082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (5318252907925000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (5318252907925000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3945443108717132947823 : Int) * 5318252907925000000000 = (3945443108717132947823 : Int) * 5318252907925000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G006082P01AtanMagnitude = q11EdgeS005G006082P01AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G006082P01AtanIndex_exact : atIdx q11EdgeS005G006082P01AtanReduced = q11EdgeS005G006082P01AtanIndex := by
  have hBridge1 : q11EdgeS005G006082P01AtanReduced = N3.frac (3945443108717132947823) (5318252907925000000000) := by simp only [q11EdgeS005G006082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (5318252907925000000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 5318252907925000000000 ≤ (3945443108717132947823 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G006082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (5318252907925000000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 5318252907925000000000 ≤ (3945443108717132947823 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G006082P01AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (5318252907925000000000 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 5318252907925000000000 ≤ (3945443108717132947823 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G006082P01AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G006082P01AtanIndex]
theorem q11EdgeS005G006082P01AtanRatio_exact : (q11EdgeS005G006082P01AtanReduced - (q11EdgeS005G006082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS005G006082P01AtanReduced * ((q11EdgeS005G006082P01AtanIndex : Rat) / 4)) = q11EdgeS005G006082P01AtanRatio := by
  have hBridge1 : q11EdgeS005G006082P01AtanReduced = N3.frac (3945443108717132947823) (5318252907925000000000) := by simp only [q11EdgeS005G006082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G006082P01AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G006082P01AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G006082P01AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G006082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5318252907925000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5318252907925000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((3945443108717132947823 : Int) * 4 - (3 : Int) * 5318252907925000000000) * (5318252907925000000000 : Int) = (-43246572226617052177 : Int) * 5318252907925000000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G006082P01AtanReduced - ((q11EdgeS005G006082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-43246572226617052177) (5318252907925000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5318252907925000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (21273011631700000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3945443108717132947823 : Int) * (3 : Int) * (21273011631700000000000 : Int) = (11836329326151398843469 : Int) * 5318252907925000000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G006082P01AtanReduced * ((q11EdgeS005G006082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (11836329326151398843469) (21273011631700000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (21273011631700000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (21273011631700000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 21273011631700000000000 + (11836329326151398843469 : Int) * 1) * (21273011631700000000000 : Int) = (33109340957851398843469 : Int) * 1 * 21273011631700000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G006082P01AtanReduced * ((q11EdgeS005G006082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (33109340957851398843469) (21273011631700000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5318252907925000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (21273011631700000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (33109340957851398843469 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (33109340957851398843469 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-43246572226617052177 : Int) * 21273011631700000000000 * (33109340957851398843469 : Int) = (-172986288906468208708 : Int) * 5318252907925000000000 * (33109340957851398843469 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G006082P01AtanReduced - ((q11EdgeS005G006082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G006082P01AtanReduced * ((q11EdgeS005G006082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-172986288906468208708) (33109340957851398843469) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G006082P01AtanRatio = N3.frac (-172986288906468208708) (33109340957851398843469) := by simp only [q11EdgeS005G006082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (33109340957851398843469 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (33109340957851398843469 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-172986288906468208708 : Int) * 33109340957851398843469 = (-172986288906468208708 : Int) * 33109340957851398843469 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G006082P01AtanReduced - ((q11EdgeS005G006082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G006082P01AtanReduced * ((q11EdgeS005G006082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G006082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G006082P01AtanDown_exact : rdn q11EdgeS005G006082P01AtanRatio = q11EdgeS005G006082P01AtanDown := by
  have hBridge1 : q11EdgeS005G006082P01AtanRatio = N3.frac (-172986288906468208708) (33109340957851398843469) := by simp only [q11EdgeS005G006082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (33109340957851398843469 : Nat) := by decide +kernel
  have hInt3 : (-5744615586 : Int) * 33109340957851398843469 ≤ (-172986288906468208708 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-172986288906468208708 : Int) * 1099511627776 < ((-5744615586 : Int)+1) * 33109340957851398843469 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G006082P01AtanRatio) = N3.frac (-5744615586) 1099511627776 := root129_rdn_cert (-5744615586 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G006082P01AtanDown = N3.frac (-2872307793) (549755813888) := by simp only [q11EdgeS005G006082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-5744615586 : Int) * 549755813888 = (-2872307793 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G006082P01AtanRatio) = q11EdgeS005G006082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G006082P01AtanUp_exact : rup q11EdgeS005G006082P01AtanRatio = q11EdgeS005G006082P01AtanUp := by
  have hBridge1 : q11EdgeS005G006082P01AtanRatio = N3.frac (-172986288906468208708) (33109340957851398843469) := by simp only [q11EdgeS005G006082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (33109340957851398843469 : Nat) := by decide +kernel
  have hInt3 : ((-5744615585 : Int)-1) * 33109340957851398843469 < (-172986288906468208708 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-172986288906468208708 : Int) * 1099511627776 ≤ (-5744615585 : Int) * 33109340957851398843469 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G006082P01AtanRatio) = N3.frac (-5744615585) 1099511627776 := root129_rup_cert (-5744615585 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G006082P01AtanUp = N3.frac (-5744615585) (1099511627776) := by simp only [q11EdgeS005G006082P01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-5744615585 : Int) * 1099511627776 = (-5744615585 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G006082P01AtanRatio) = q11EdgeS005G006082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G006082P01AtanH0 : Rat := ((970856598769329526615180324690718799627359783582775945319245388306137770363487247552428368914635434597383225514148701053 : Rat) / (385 * 2 ^ 390))
def q11EdgeS005G006082P01AtanH1 : Rat := ((3212271641284161017449082051899289721592494143603756321798948743634405146644230139231254014010089 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS005G006082P01AtanH2 : Rat := ((2125696427654551391201289166413935678347313283665729452508096334483020093 : Rat) / (385 * 2 ^ 234))
def q11EdgeS005G006082P01AtanH3 : Rat := ((1004761043244741047474080097131324987771539432135 : Rat) / (77 * 2 ^ 156))
def q11EdgeS005G006082P01AtanH4 : Rat := ((3324471752571710673664343 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G006082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G006082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G006082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G006082P01AtanP1 : Rat := ((8250152057728530849 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G006082P01AtanP2 : Rat := ((68065008975642311814461369983944660801 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G006082P01AtanP3 : Rat := ((561546673859706340488531187666591372633643737759369550049 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G006082P01AtanP4 : Rat := ((4632845446854268469457535929962974544025629532121495102593288656794945961601 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G006082P01AtanP5 : Rat := ((38221679396502998019207856314063271588735614928276480155371392044493221139143224763571297929249 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G006082P01AtanP6 : Rat := ((315334666922899400255774758058008355993911317419939246598791307869153556060144851172035842946755899767620715902401 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G006082P01AtanH6_exact : hsum (-q11EdgeS005G006082P01AtanDown ^ 2) 6 0 = q11EdgeS005G006082P01AtanH6 := by
  have hBridge1 : q11EdgeS005G006082P01AtanDown = N3.frac (-2872307793) (549755813888) := by simp only [q11EdgeS005G006082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2872307793 : Int) * (-2872307793 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (8250152057728530849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G006082P01AtanDown * q11EdgeS005G006082P01AtanDown) = N3.frac (8250152057728530849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P01AtanDown ^ 2) = (q11EdgeS005G006082P01AtanDown * q11EdgeS005G006082P01AtanDown) := pow_two q11EdgeS005G006082P01AtanDown
  have hBridge8 : (q11EdgeS005G006082P01AtanDown ^ 2) = N3.frac (8250152057728530849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082P01AtanDown ^ 2)) = N3.frac (-8250152057728530849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8250152057728530849) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082P01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G006082P01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G006082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G006082P01AtanH5_exact : hsum (-q11EdgeS005G006082P01AtanDown ^ 2) 5 1 = q11EdgeS005G006082P01AtanH5 := by
  have hBridge1 : q11EdgeS005G006082P01AtanDown = N3.frac (-2872307793) (549755813888) := by simp only [q11EdgeS005G006082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2872307793 : Int) * (-2872307793 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (8250152057728530849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G006082P01AtanDown * q11EdgeS005G006082P01AtanDown) = N3.frac (8250152057728530849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P01AtanDown ^ 2) = (q11EdgeS005G006082P01AtanDown * q11EdgeS005G006082P01AtanDown) := pow_two q11EdgeS005G006082P01AtanDown
  have hBridge8 : (q11EdgeS005G006082P01AtanDown ^ 2) = N3.frac (8250152057728530849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082P01AtanDown ^ 2)) = N3.frac (-8250152057728530849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8250152057728530849) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082P01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G006082P01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G006082P01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G006082P01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-8250152057728530849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G006082P01AtanDown ^ 2)) * q11EdgeS005G006082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G006082P01AtanDown ^ 2)) * q11EdgeS005G006082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G006082P01AtanDown ^ 2)) * q11EdgeS005G006082P01AtanH6)) = q11EdgeS005G006082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G006082P01AtanDown ^ 2) 5 0 q11EdgeS005G006082P01AtanH6 q11EdgeS005G006082P01AtanH5 q11EdgeS005G006082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3501544284b3e68f : q11EdgeS005G006082P01AtanH4 = N3.frac (3324471752571710673664343) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G006082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P01AtanH4_exact : hsum (-q11EdgeS005G006082P01AtanDown ^ 2) 4 2 = q11EdgeS005G006082P01AtanH4 := by
  have hBridge1 : q11EdgeS005G006082P01AtanDown = N3.frac (-2872307793) (549755813888) := by simp only [q11EdgeS005G006082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2872307793 : Int) * (-2872307793 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (8250152057728530849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G006082P01AtanDown * q11EdgeS005G006082P01AtanDown) = N3.frac (8250152057728530849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P01AtanDown ^ 2) = (q11EdgeS005G006082P01AtanDown * q11EdgeS005G006082P01AtanDown) := pow_two q11EdgeS005G006082P01AtanDown
  have hBridge8 : (q11EdgeS005G006082P01AtanDown ^ 2) = N3.frac (8250152057728530849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082P01AtanDown ^ 2)) = N3.frac (-8250152057728530849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8250152057728530849) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082P01AtanH4 = N3.frac (3324471752571710673664343) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3501544284b3e68f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G006082P01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G006082P01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-8250152057728530849 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-8250152057728530849 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G006082P01AtanDown ^ 2)) * q11EdgeS005G006082P01AtanH5) = N3.frac (-8250152057728530849) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-8250152057728530849 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324471752571710673664343 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G006082P01AtanDown ^ 2)) * q11EdgeS005G006082P01AtanH5)) = N3.frac (3324471752571710673664343) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324471752571710673664343 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324471752571710673664343 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G006082P01AtanDown ^ 2)) * q11EdgeS005G006082P01AtanH5)) = q11EdgeS005G006082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G006082P01AtanDown ^ 2) 4 1 q11EdgeS005G006082P01AtanH5 q11EdgeS005G006082P01AtanH4 q11EdgeS005G006082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9285989489253eb2 : q11EdgeS005G006082P01AtanH3 = N3.frac (1004761043244741047474080097131324987771539432135) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G006082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P01AtanH3_exact : hsum (-q11EdgeS005G006082P01AtanDown ^ 2) 3 3 = q11EdgeS005G006082P01AtanH3 := by
  have hBridge1 : q11EdgeS005G006082P01AtanDown = N3.frac (-2872307793) (549755813888) := by simp only [q11EdgeS005G006082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2872307793 : Int) * (-2872307793 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (8250152057728530849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G006082P01AtanDown * q11EdgeS005G006082P01AtanDown) = N3.frac (8250152057728530849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P01AtanDown ^ 2) = (q11EdgeS005G006082P01AtanDown * q11EdgeS005G006082P01AtanDown) := pow_two q11EdgeS005G006082P01AtanDown
  have hBridge8 : (q11EdgeS005G006082P01AtanDown ^ 2) = N3.frac (8250152057728530849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082P01AtanDown ^ 2)) = N3.frac (-8250152057728530849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8250152057728530849) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082P01AtanH3 = N3.frac (1004761043244741047474080097131324987771539432135) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9285989489253eb2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G006082P01AtanH4 = N3.frac (3324471752571710673664343) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3501544284b3e68f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-8250152057728530849 : Int) * (3324471752571710673664343 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-3047488607815541564746480159941177416313023 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G006082P01AtanDown ^ 2)) * q11EdgeS005G006082P01AtanH4) = N3.frac (-3047488607815541564746480159941177416313023) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-3047488607815541564746480159941177416313023 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1004761043244741047474080097131324987771539432135 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G006082P01AtanDown ^ 2)) * q11EdgeS005G006082P01AtanH4)) = N3.frac (1004761043244741047474080097131324987771539432135) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1004761043244741047474080097131324987771539432135 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1004761043244741047474080097131324987771539432135 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G006082P01AtanDown ^ 2)) * q11EdgeS005G006082P01AtanH4)) = q11EdgeS005G006082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G006082P01AtanDown ^ 2) 3 2 q11EdgeS005G006082P01AtanH4 q11EdgeS005G006082P01AtanH3 q11EdgeS005G006082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f71e96a1a5f725c7 : q11EdgeS005G006082P01AtanH2 = N3.frac (2125696427654551391201289166413935678347313283665729452508096334483020093) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G006082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P01AtanH2_exact : hsum (-q11EdgeS005G006082P01AtanDown ^ 2) 2 4 = q11EdgeS005G006082P01AtanH2 := by
  have hBridge1 : q11EdgeS005G006082P01AtanDown = N3.frac (-2872307793) (549755813888) := by simp only [q11EdgeS005G006082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2872307793 : Int) * (-2872307793 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (8250152057728530849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G006082P01AtanDown * q11EdgeS005G006082P01AtanDown) = N3.frac (8250152057728530849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P01AtanDown ^ 2) = (q11EdgeS005G006082P01AtanDown * q11EdgeS005G006082P01AtanDown) := pow_two q11EdgeS005G006082P01AtanDown
  have hBridge8 : (q11EdgeS005G006082P01AtanDown ^ 2) = N3.frac (8250152057728530849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082P01AtanDown ^ 2)) = N3.frac (-8250152057728530849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8250152057728530849) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082P01AtanH2 = N3.frac (2125696427654551391201289166413935678347313283665729452508096334483020093) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f71e96a1a5f725c7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G006082P01AtanH3 = N3.frac (1004761043244741047474080097131324987771539432135) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9285989489253eb2
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-8250152057728530849 : Int) * (1004761043244741047474080097131324987771539432135 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-8289431388451065723127833477632201525655952549921296392225289432615 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G006082P01AtanDown ^ 2)) * q11EdgeS005G006082P01AtanH3) = N3.frac (-8289431388451065723127833477632201525655952549921296392225289432615) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-8289431388451065723127833477632201525655952549921296392225289432615 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2125696427654551391201289166413935678347313283665729452508096334483020093 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G006082P01AtanDown ^ 2)) * q11EdgeS005G006082P01AtanH3)) = N3.frac (2125696427654551391201289166413935678347313283665729452508096334483020093) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2125696427654551391201289166413935678347313283665729452508096334483020093 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2125696427654551391201289166413935678347313283665729452508096334483020093 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G006082P01AtanDown ^ 2)) * q11EdgeS005G006082P01AtanH3)) = q11EdgeS005G006082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G006082P01AtanDown ^ 2) 2 3 q11EdgeS005G006082P01AtanH3 q11EdgeS005G006082P01AtanH2 q11EdgeS005G006082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_89eaaac342cbeb5d : q11EdgeS005G006082P01AtanH1 = N3.frac (3212271641284161017449082051899289721592494143603756321798948743634405146644230139231254014010089) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G006082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P01AtanH1_exact : hsum (-q11EdgeS005G006082P01AtanDown ^ 2) 1 5 = q11EdgeS005G006082P01AtanH1 := by
  have hBridge1 : q11EdgeS005G006082P01AtanDown = N3.frac (-2872307793) (549755813888) := by simp only [q11EdgeS005G006082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2872307793 : Int) * (-2872307793 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (8250152057728530849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G006082P01AtanDown * q11EdgeS005G006082P01AtanDown) = N3.frac (8250152057728530849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P01AtanDown ^ 2) = (q11EdgeS005G006082P01AtanDown * q11EdgeS005G006082P01AtanDown) := pow_two q11EdgeS005G006082P01AtanDown
  have hBridge8 : (q11EdgeS005G006082P01AtanDown ^ 2) = N3.frac (8250152057728530849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082P01AtanDown ^ 2)) = N3.frac (-8250152057728530849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8250152057728530849) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082P01AtanH1 = N3.frac (3212271641284161017449082051899289721592494143603756321798948743634405146644230139231254014010089) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_89eaaac342cbeb5d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G006082P01AtanH2 = N3.frac (2125696427654551391201289166413935678347313283665729452508096334483020093) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f71e96a1a5f725c7
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-8250152057728530849 : Int) * (2125696427654551391201289166413935678347313283665729452508096334483020093 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-17537318756720384268686964921087753076484823892836001406433126493329276853770983905437348957 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G006082P01AtanDown ^ 2)) * q11EdgeS005G006082P01AtanH2) = N3.frac (-17537318756720384268686964921087753076484823892836001406433126493329276853770983905437348957) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-17537318756720384268686964921087753076484823892836001406433126493329276853770983905437348957 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3212271641284161017449082051899289721592494143603756321798948743634405146644230139231254014010089 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G006082P01AtanDown ^ 2)) * q11EdgeS005G006082P01AtanH2)) = N3.frac (3212271641284161017449082051899289721592494143603756321798948743634405146644230139231254014010089) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3212271641284161017449082051899289721592494143603756321798948743634405146644230139231254014010089 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3212271641284161017449082051899289721592494143603756321798948743634405146644230139231254014010089 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G006082P01AtanDown ^ 2)) * q11EdgeS005G006082P01AtanH2)) = q11EdgeS005G006082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G006082P01AtanDown ^ 2) 1 4 q11EdgeS005G006082P01AtanH2 q11EdgeS005G006082P01AtanH1 q11EdgeS005G006082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_bd4c9c463407a8c0 : q11EdgeS005G006082P01AtanH0 = N3.frac (970856598769329526615180324690718799627359783582775945319245388306137770363487247552428368914635434597383225514148701053) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G006082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P01AtanH0_exact : hsum (-q11EdgeS005G006082P01AtanDown ^ 2) 0 6 = q11EdgeS005G006082P01AtanH0 := by
  have hBridge1 : q11EdgeS005G006082P01AtanDown = N3.frac (-2872307793) (549755813888) := by simp only [q11EdgeS005G006082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2872307793 : Int) * (-2872307793 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (8250152057728530849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G006082P01AtanDown * q11EdgeS005G006082P01AtanDown) = N3.frac (8250152057728530849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P01AtanDown ^ 2) = (q11EdgeS005G006082P01AtanDown * q11EdgeS005G006082P01AtanDown) := pow_two q11EdgeS005G006082P01AtanDown
  have hBridge8 : (q11EdgeS005G006082P01AtanDown ^ 2) = N3.frac (8250152057728530849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082P01AtanDown ^ 2)) = N3.frac (-8250152057728530849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8250152057728530849) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082P01AtanH0 = N3.frac (970856598769329526615180324690718799627359783582775945319245388306137770363487247552428368914635434597383225514148701053) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_bd4c9c463407a8c0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G006082P01AtanH1 = N3.frac (3212271641284161017449082051899289721592494143603756321798948743634405146644230139231254014010089) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_89eaaac342cbeb5d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-8250152057728530849 : Int) * (3212271641284161017449082051899289721592494143603756321798948743634405146644230139231254014010089 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-8833909830441175375223376819844529804992041492660579000561174476814086204021912819151605728886792092088167011245187 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G006082P01AtanDown ^ 2)) * q11EdgeS005G006082P01AtanH1) = N3.frac (-8833909830441175375223376819844529804992041492660579000561174476814086204021912819151605728886792092088167011245187) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-8833909830441175375223376819844529804992041492660579000561174476814086204021912819151605728886792092088167011245187 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970856598769329526615180324690718799627359783582775945319245388306137770363487247552428368914635434597383225514148701053 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G006082P01AtanDown ^ 2)) * q11EdgeS005G006082P01AtanH1)) = N3.frac (970856598769329526615180324690718799627359783582775945319245388306137770363487247552428368914635434597383225514148701053) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970856598769329526615180324690718799627359783582775945319245388306137770363487247552428368914635434597383225514148701053 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970856598769329526615180324690718799627359783582775945319245388306137770363487247552428368914635434597383225514148701053 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G006082P01AtanDown ^ 2)) * q11EdgeS005G006082P01AtanH1)) = q11EdgeS005G006082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G006082P01AtanDown ^ 2) 0 5 q11EdgeS005G006082P01AtanH1 q11EdgeS005G006082P01AtanH0 q11EdgeS005G006082P01AtanH1_exact hBridge33
theorem q11EdgeS005G006082P01AtanP0_exact : (q11EdgeS005G006082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G006082P01AtanP0 := by
  have hBridge1 : q11EdgeS005G006082P01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G006082P01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G006082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d8c04d8c84a37738 : q11EdgeS005G006082P01AtanP1 = N3.frac (8250152057728530849) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G006082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P01AtanP1_exact : (q11EdgeS005G006082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G006082P01AtanP1 := by
  have hBridge1 : q11EdgeS005G006082P01AtanP1 = N3.frac (8250152057728530849) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d8c04d8c84a37738
  have hBridge2 : q11EdgeS005G006082P01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G006082P01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082P01AtanDown = N3.frac (-2872307793) (549755813888) := by simp only [q11EdgeS005G006082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2872307793 : Int) * (-2872307793 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (8250152057728530849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G006082P01AtanDown * q11EdgeS005G006082P01AtanDown) = N3.frac (8250152057728530849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P01AtanDown ^ 2) = (q11EdgeS005G006082P01AtanDown * q11EdgeS005G006082P01AtanDown) := pow_two q11EdgeS005G006082P01AtanDown
  have hBridge10 : (q11EdgeS005G006082P01AtanDown ^ 2) = N3.frac (8250152057728530849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (8250152057728530849 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (8250152057728530849 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G006082P01AtanP0 * (q11EdgeS005G006082P01AtanDown ^ 2)) = N3.frac (8250152057728530849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8250152057728530849 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (8250152057728530849 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082P01AtanP0 * (q11EdgeS005G006082P01AtanDown ^ 2)) = q11EdgeS005G006082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P01AtanDown ^ 2) 0 q11EdgeS005G006082P01AtanP0 q11EdgeS005G006082P01AtanP1 q11EdgeS005G006082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_991632d8c42b2f82 : q11EdgeS005G006082P01AtanP2 = N3.frac (68065008975642311814461369983944660801) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G006082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P01AtanP2_exact : (q11EdgeS005G006082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G006082P01AtanP2 := by
  have hBridge1 : q11EdgeS005G006082P01AtanP2 = N3.frac (68065008975642311814461369983944660801) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_991632d8c42b2f82
  have hBridge2 : q11EdgeS005G006082P01AtanP1 = N3.frac (8250152057728530849) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d8c04d8c84a37738
  have hBridge3 : q11EdgeS005G006082P01AtanDown = N3.frac (-2872307793) (549755813888) := by simp only [q11EdgeS005G006082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2872307793 : Int) * (-2872307793 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (8250152057728530849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G006082P01AtanDown * q11EdgeS005G006082P01AtanDown) = N3.frac (8250152057728530849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P01AtanDown ^ 2) = (q11EdgeS005G006082P01AtanDown * q11EdgeS005G006082P01AtanDown) := pow_two q11EdgeS005G006082P01AtanDown
  have hBridge10 : (q11EdgeS005G006082P01AtanDown ^ 2) = N3.frac (8250152057728530849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8250152057728530849 : Int) * (8250152057728530849 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (68065008975642311814461369983944660801 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G006082P01AtanP1 * (q11EdgeS005G006082P01AtanDown ^ 2)) = N3.frac (68065008975642311814461369983944660801) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (68065008975642311814461369983944660801 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (68065008975642311814461369983944660801 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082P01AtanP1 * (q11EdgeS005G006082P01AtanDown ^ 2)) = q11EdgeS005G006082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P01AtanDown ^ 2) 1 q11EdgeS005G006082P01AtanP1 q11EdgeS005G006082P01AtanP2 q11EdgeS005G006082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_df329f2ce69a57b4 : q11EdgeS005G006082P01AtanP3 = N3.frac (561546673859706340488531187666591372633643737759369550049) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G006082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P01AtanP3_exact : (q11EdgeS005G006082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G006082P01AtanP3 := by
  have hBridge1 : q11EdgeS005G006082P01AtanP3 = N3.frac (561546673859706340488531187666591372633643737759369550049) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_df329f2ce69a57b4
  have hBridge2 : q11EdgeS005G006082P01AtanP2 = N3.frac (68065008975642311814461369983944660801) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_991632d8c42b2f82
  have hBridge3 : q11EdgeS005G006082P01AtanDown = N3.frac (-2872307793) (549755813888) := by simp only [q11EdgeS005G006082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2872307793 : Int) * (-2872307793 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (8250152057728530849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G006082P01AtanDown * q11EdgeS005G006082P01AtanDown) = N3.frac (8250152057728530849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P01AtanDown ^ 2) = (q11EdgeS005G006082P01AtanDown * q11EdgeS005G006082P01AtanDown) := pow_two q11EdgeS005G006082P01AtanDown
  have hBridge10 : (q11EdgeS005G006082P01AtanDown ^ 2) = N3.frac (8250152057728530849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (68065008975642311814461369983944660801 : Int) * (8250152057728530849 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (561546673859706340488531187666591372633643737759369550049 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G006082P01AtanP2 * (q11EdgeS005G006082P01AtanDown ^ 2)) = N3.frac (561546673859706340488531187666591372633643737759369550049) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (561546673859706340488531187666591372633643737759369550049 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (561546673859706340488531187666591372633643737759369550049 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082P01AtanP2 * (q11EdgeS005G006082P01AtanDown ^ 2)) = q11EdgeS005G006082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P01AtanDown ^ 2) 2 q11EdgeS005G006082P01AtanP2 q11EdgeS005G006082P01AtanP3 q11EdgeS005G006082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_196b2bc822895d3d : q11EdgeS005G006082P01AtanP4 = N3.frac (4632845446854268469457535929962974544025629532121495102593288656794945961601) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G006082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P01AtanP4_exact : (q11EdgeS005G006082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G006082P01AtanP4 := by
  have hBridge1 : q11EdgeS005G006082P01AtanP4 = N3.frac (4632845446854268469457535929962974544025629532121495102593288656794945961601) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_196b2bc822895d3d
  have hBridge2 : q11EdgeS005G006082P01AtanP3 = N3.frac (561546673859706340488531187666591372633643737759369550049) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_df329f2ce69a57b4
  have hBridge3 : q11EdgeS005G006082P01AtanDown = N3.frac (-2872307793) (549755813888) := by simp only [q11EdgeS005G006082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2872307793 : Int) * (-2872307793 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (8250152057728530849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G006082P01AtanDown * q11EdgeS005G006082P01AtanDown) = N3.frac (8250152057728530849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P01AtanDown ^ 2) = (q11EdgeS005G006082P01AtanDown * q11EdgeS005G006082P01AtanDown) := pow_two q11EdgeS005G006082P01AtanDown
  have hBridge10 : (q11EdgeS005G006082P01AtanDown ^ 2) = N3.frac (8250152057728530849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (561546673859706340488531187666591372633643737759369550049 : Int) * (8250152057728530849 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (4632845446854268469457535929962974544025629532121495102593288656794945961601 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G006082P01AtanP3 * (q11EdgeS005G006082P01AtanDown ^ 2)) = N3.frac (4632845446854268469457535929962974544025629532121495102593288656794945961601) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4632845446854268469457535929962974544025629532121495102593288656794945961601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (4632845446854268469457535929962974544025629532121495102593288656794945961601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082P01AtanP3 * (q11EdgeS005G006082P01AtanDown ^ 2)) = q11EdgeS005G006082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P01AtanDown ^ 2) 3 q11EdgeS005G006082P01AtanP3 q11EdgeS005G006082P01AtanP4 q11EdgeS005G006082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_35332623fafb12c4 : q11EdgeS005G006082P01AtanP5 = N3.frac (38221679396502998019207856314063271588735614928276480155371392044493221139143224763571297929249) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G006082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P01AtanP5_exact : (q11EdgeS005G006082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G006082P01AtanP5 := by
  have hBridge1 : q11EdgeS005G006082P01AtanP5 = N3.frac (38221679396502998019207856314063271588735614928276480155371392044493221139143224763571297929249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_35332623fafb12c4
  have hBridge2 : q11EdgeS005G006082P01AtanP4 = N3.frac (4632845446854268469457535929962974544025629532121495102593288656794945961601) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_196b2bc822895d3d
  have hBridge3 : q11EdgeS005G006082P01AtanDown = N3.frac (-2872307793) (549755813888) := by simp only [q11EdgeS005G006082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2872307793 : Int) * (-2872307793 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (8250152057728530849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G006082P01AtanDown * q11EdgeS005G006082P01AtanDown) = N3.frac (8250152057728530849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P01AtanDown ^ 2) = (q11EdgeS005G006082P01AtanDown * q11EdgeS005G006082P01AtanDown) := pow_two q11EdgeS005G006082P01AtanDown
  have hBridge10 : (q11EdgeS005G006082P01AtanDown ^ 2) = N3.frac (8250152057728530849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4632845446854268469457535929962974544025629532121495102593288656794945961601 : Int) * (8250152057728530849 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (38221679396502998019207856314063271588735614928276480155371392044493221139143224763571297929249 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G006082P01AtanP4 * (q11EdgeS005G006082P01AtanDown ^ 2)) = N3.frac (38221679396502998019207856314063271588735614928276480155371392044493221139143224763571297929249) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (38221679396502998019207856314063271588735614928276480155371392044493221139143224763571297929249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (38221679396502998019207856314063271588735614928276480155371392044493221139143224763571297929249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082P01AtanP4 * (q11EdgeS005G006082P01AtanDown ^ 2)) = q11EdgeS005G006082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P01AtanDown ^ 2) 4 q11EdgeS005G006082P01AtanP4 q11EdgeS005G006082P01AtanP5 q11EdgeS005G006082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_39ccb4144216dd6b : q11EdgeS005G006082P01AtanP6 = N3.frac (315334666922899400255774758058008355993911317419939246598791307869153556060144851172035842946755899767620715902401) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G006082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P01AtanP6_exact : (q11EdgeS005G006082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G006082P01AtanP6 := by
  have hBridge1 : q11EdgeS005G006082P01AtanP6 = N3.frac (315334666922899400255774758058008355993911317419939246598791307869153556060144851172035842946755899767620715902401) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_39ccb4144216dd6b
  have hBridge2 : q11EdgeS005G006082P01AtanP5 = N3.frac (38221679396502998019207856314063271588735614928276480155371392044493221139143224763571297929249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_35332623fafb12c4
  have hBridge3 : q11EdgeS005G006082P01AtanDown = N3.frac (-2872307793) (549755813888) := by simp only [q11EdgeS005G006082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2872307793 : Int) * (-2872307793 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (8250152057728530849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G006082P01AtanDown * q11EdgeS005G006082P01AtanDown) = N3.frac (8250152057728530849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P01AtanDown ^ 2) = (q11EdgeS005G006082P01AtanDown * q11EdgeS005G006082P01AtanDown) := pow_two q11EdgeS005G006082P01AtanDown
  have hBridge10 : (q11EdgeS005G006082P01AtanDown ^ 2) = N3.frac (8250152057728530849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (38221679396502998019207856314063271588735614928276480155371392044493221139143224763571297929249 : Int) * (8250152057728530849 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (315334666922899400255774758058008355993911317419939246598791307869153556060144851172035842946755899767620715902401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G006082P01AtanP5 * (q11EdgeS005G006082P01AtanDown ^ 2)) = N3.frac (315334666922899400255774758058008355993911317419939246598791307869153556060144851172035842946755899767620715902401) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (315334666922899400255774758058008355993911317419939246598791307869153556060144851172035842946755899767620715902401 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (315334666922899400255774758058008355993911317419939246598791307869153556060144851172035842946755899767620715902401 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082P01AtanP5 * (q11EdgeS005G006082P01AtanDown ^ 2)) = q11EdgeS005G006082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P01AtanDown ^ 2) 5 q11EdgeS005G006082P01AtanP5 q11EdgeS005G006082P01AtanP6 q11EdgeS005G006082P01AtanP5_exact hBridge19
def q11EdgeS005G006082P01AtanSeries : QI := ⟨((-10956430227798066360440532908090784714097571731954443895725114505880570949113728470233019074469219739028727633715323478104211770624330739109783522937621393 : Rat) / (5005 * 2 ^ 507)), ((-10956430225890796890917639704504585261416299671129438493822906937705386073772228443019563332653496633571039530848111491924147718404890527127251430331692143 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS005G006082P01AtanShifted : QI := ⟨((127649993527188154006484077818361866670850213080065824393818398528816911359825009291821118833597571111912709060435712122241846785122219185296180436209516210471165715895103 : Rat) / (477313995361328125 * 2 ^ 507)), ((127649993527370045397439045141915789684564671727622190219736431854827826534507252239329984466336105449175635758625912854035937828359802373913302803671625324946958065511617 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS005G006082P01AtanPositive : QI := ⟨((127649993527188154006484077818361866670850213080065824393818398528816911359825009291821118833597571111912709060435712122241846785122219185296180436209516210471165715895103 : Rat) / (477313995361328125 * 2 ^ 507)), ((127649993527370045397439045141915789684564671727622190219736431854827826534507252239329984466336105449175635758625912854035937828359802373913302803671625324946958065511617 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS005G006082P01AtanValue : QI := ⟨((701792388289 : Rat) / 1099511627776), ((701792388291 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_0b31152d01d79e45 : q11EdgeS005G006082P01AtanSeries.lo = N3.frac (-10956430227798066360440532908090784714097571731954443895725114505880570949113728470233019074469219739028727633715323478104211770624330739109783522937621393) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G006082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9f2550f5511e826b : q11EdgeS005G006082P01AtanSeries.hi = N3.frac (-10956430225890796890917639704504585261416299671129438493822906937705386073772228443019563332653496633571039530848111491924147718404890527127251430331692143) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G006082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P01AtanSeries_exact : atser q11EdgeS005G006082P01AtanRatio = q11EdgeS005G006082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G006082P01AtanRatio q11EdgeS005G006082P01AtanDown q11EdgeS005G006082P01AtanUp q11EdgeS005G006082P01AtanH0 q11EdgeS005G006082P01AtanP6 q11EdgeS005G006082P01AtanSeries
    q11EdgeS005G006082P01AtanDown_exact q11EdgeS005G006082P01AtanUp_exact q11EdgeS005G006082P01AtanH0_exact q11EdgeS005G006082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082P01AtanDown = N3.frac (-2872307793) (549755813888) := by simp only [q11EdgeS005G006082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G006082P01AtanUp = N3.frac (-5744615585) (1099511627776) := by simp only [q11EdgeS005G006082P01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G006082P01AtanH0 = N3.frac (970856598769329526615180324690718799627359783582775945319245388306137770363487247552428368914635434597383225514148701053) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_bd4c9c463407a8c0
  have hBridge7 : q11EdgeS005G006082P01AtanP6 = N3.frac (315334666922899400255774758058008355993911317419939246598791307869153556060144851172035842946755899767620715902401) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_39ccb4144216dd6b
  have hInt8 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-2872307793 : Int) * 1 < (0 : Int) * 549755813888 := by decide +kernel
  have hBridge11 : q11EdgeS005G006082P01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-2872307793 : Int) * (970856598769329526615180324690718799627359783582775945319245388306137770363487247552428368914635434597383225514148701053 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (-2788598974530619408681783358709421922941271002399600808313410401711030587546688863800960180107786310548005656051765745795359206029 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G006082P01AtanDown * q11EdgeS005G006082P01AtanH0) = N3.frac (-2788598974530619408681783358709421922941271002399600808313410401711030587546688863800960180107786310548005656051765745795359206029) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G006082P01AtanDown) = N3.frac (2872307793) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-2872307793) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (2872307793 : Int) * (315334666922899400255774758058008355993911317419939246598791307869153556060144851172035842946755899767620715902401 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (905738221205703277509688030822706946980429737576188151592257017973231983385216432730263735371291054971263871354705419710993 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G006082P01AtanDown) * q11EdgeS005G006082P01AtanP6) = N3.frac (905738221205703277509688030822706946980429737576188151592257017973231983385216432730263735371291054971263871354705419710993) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (905738221205703277509688030822706946980429737576188151592257017973231983385216432730263735371291054971263871354705419710993 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (905738221205703277509688030822706946980429737576188151592257017973231983385216432730263735371291054971263871354705419710993 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G006082P01AtanDown) * q11EdgeS005G006082P01AtanP6) / (13 : Rat)) = N3.frac (905738221205703277509688030822706946980429737576188151592257017973231983385216432730263735371291054971263871354705419710993) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-2788598974530619408681783358709421922941271002399600808313410401711030587546688863800960180107786310548005656051765745795359206029 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (905738221205703277509688030822706946980429737576188151592257017973231983385216432730263735371291054971263871354705419710993 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-10956430227798066360440532908090784714097571731954443895725114505880570949113728470233019074469219739028727633715323478104211770624330739109783522937621393 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G006082P01AtanDown * q11EdgeS005G006082P01AtanH0) - (((-q11EdgeS005G006082P01AtanDown) * q11EdgeS005G006082P01AtanP6) / (13 : Rat))) = N3.frac (-10956430227798066360440532908090784714097571731954443895725114505880570949113728470233019074469219739028727633715323478104211770624330739109783522937621393) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-2788598974530619408681783358709421922941271002399600808313410401711030587546688863800960180107786310548005656051765745795359206029 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (905738221205703277509688030822706946980429737576188151592257017973231983385216432730263735371291054971263871354705419710993 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-10956430227798066360440532907393366283769180208271984111991630156705640051180063593506981170629831111822110980513020401868317658296457558166660349760156783 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G006082P01AtanDown * q11EdgeS005G006082P01AtanH0) + (((-q11EdgeS005G006082P01AtanDown) * q11EdgeS005G006082P01AtanP6) / (13 : Rat))) = N3.frac (-10956430227798066360440532907393366283769180208271984111991630156705640051180063593506981170629831111822110980513020401868317658296457558166660349760156783) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-5744615585 : Int) * 549755813888 - (-2872307793 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge44 : (q11EdgeS005G006082P01AtanUp - q11EdgeS005G006082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-10956430227798066360440532907393366283769180208271984111991630156705640051180063593506981170629831111822110980513020401868317658296457558166660349760156783 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-10956430225890796890917639704504585261416299671129438493822906937705386073772228443019563332653496633571039530848111491924147718404890527127251430331692143 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G006082P01AtanDown * q11EdgeS005G006082P01AtanH0) + (((-q11EdgeS005G006082P01AtanDown) * q11EdgeS005G006082P01AtanP6) / (13 : Rat))) + (q11EdgeS005G006082P01AtanUp - q11EdgeS005G006082P01AtanDown)) = N3.frac (-10956430225890796890917639704504585261416299671129438493822906937705386073772228443019563332653496633571039530848111491924147718404890527127251430331692143) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G006082P01AtanSeries.lo = N3.frac (-10956430227798066360440532908090784714097571731954443895725114505880570949113728470233019074469219739028727633715323478104211770624330739109783522937621393) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0b31152d01d79e45
  have hBridge53 : q11EdgeS005G006082P01AtanSeries.hi = N3.frac (-10956430225890796890917639704504585261416299671129438493822906937705386073772228443019563332653496633571039530848111491924147718404890527127251430331692143) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9f2550f5511e826b
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-10956430227798066360440532908090784714097571731954443895725114505880570949113728470233019074469219739028727633715323478104211770624330739109783522937621393 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (-10956430227798066360440532908090784714097571731954443895725114505880570949113728470233019074469219739028727633715323478104211770624330739109783522937621393 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G006082P01AtanDown * q11EdgeS005G006082P01AtanH0) - (((-q11EdgeS005G006082P01AtanDown) * q11EdgeS005G006082P01AtanP6) / (13 : Rat))) = q11EdgeS005G006082P01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-10956430225890796890917639704504585261416299671129438493822906937705386073772228443019563332653496633571039530848111491924147718404890527127251430331692143 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (-10956430225890796890917639704504585261416299671129438493822906937705386073772228443019563332653496633571039530848111491924147718404890527127251430331692143 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G006082P01AtanDown * q11EdgeS005G006082P01AtanH0) + (((-q11EdgeS005G006082P01AtanDown) * q11EdgeS005G006082P01AtanP6) / (13 : Rat))) + (q11EdgeS005G006082P01AtanUp - q11EdgeS005G006082P01AtanDown)) = q11EdgeS005G006082P01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_3fda8277eadd671b : q11EdgeS005G006082P01AtanShifted.lo = N3.frac (127649993527188154006484077818361866670850213080065824393818398528816911359825009291821118833597571111912709060435712122241846785122219185296180436209516210471165715895103) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G006082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_156cf515e6bfecce : q11EdgeS005G006082P01AtanShifted.hi = N3.frac (127649993527370045397439045141915789684564671727622190219736431854827826534507252239329984466336105449175635758625912854035937828359802373913302803671625324946958065511617) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G006082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P01AtanShifted_exact : atanS q11EdgeS005G006082P01AtanReduced = q11EdgeS005G006082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G006082P01AtanReduced q11EdgeS005G006082P01AtanRatio q11EdgeS005G006082P01AtanIndex q11EdgeS005G006082P01AtanSeries q11EdgeS005G006082P01AtanShifted
    q11EdgeS005G006082P01AtanIndex_exact q11EdgeS005G006082P01AtanRatio_exact q11EdgeS005G006082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G006082P01AtanSeries.lo = N3.frac (-10956430227798066360440532908090784714097571731954443895725114505880570949113728470233019074469219739028727633715323478104211770624330739109783522937621393) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0b31152d01d79e45
  have hBridge9 : q11EdgeS005G006082P01AtanSeries.hi = N3.frac (-10956430225890796890917639704504585261416299671129438493822906937705386073772228443019563332653496633571039530848111491924147718404890527127251430331692143) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9f2550f5511e826b
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((643501108793284386802 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (-10956430227798066360440532908090784714097571731954443895725114505880570949113728470233019074469219739028727633715323478104211770624330739109783522937621393 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (127649993527188154006484077818361866670850213080065824393818398528816911359825009291821118833597571111912709060435712122241846785122219185296180436209516210471165715895103 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G006082P01AtanSeries.lo) = N3.frac (127649993527188154006484077818361866670850213080065824393818398528816911359825009291821118833597571111912709060435712122241846785122219185296180436209516210471165715895103) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((643501108793284386803 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (-10956430225890796890917639704504585261416299671129438493822906937705386073772228443019563332653496633571039530848111491924147718404890527127251430331692143 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (127649993527370045397439045141915789684564671727622190219736431854827826534507252239329984466336105449175635758625912854035937828359802373913302803671625324946958065511617 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G006082P01AtanSeries.hi) = N3.frac (127649993527370045397439045141915789684564671727622190219736431854827826534507252239329984466336105449175635758625912854035937828359802373913302803671625324946958065511617) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G006082P01AtanShifted.lo = N3.frac (127649993527188154006484077818361866670850213080065824393818398528816911359825009291821118833597571111912709060435712122241846785122219185296180436209516210471165715895103) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3fda8277eadd671b
  have hBridge21 : q11EdgeS005G006082P01AtanShifted.hi = N3.frac (127649993527370045397439045141915789684564671727622190219736431854827826534507252239329984466336105449175635758625912854035937828359802373913302803671625324946958065511617) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_156cf515e6bfecce
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (127649993527188154006484077818361866670850213080065824393818398528816911359825009291821118833597571111912709060435712122241846785122219185296180436209516210471165715895103 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (127649993527188154006484077818361866670850213080065824393818398528816911359825009291821118833597571111912709060435712122241846785122219185296180436209516210471165715895103 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G006082P01AtanSeries.lo) = q11EdgeS005G006082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (127649993527370045397439045141915789684564671727622190219736431854827826534507252239329984466336105449175635758625912854035937828359802373913302803671625324946958065511617 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (127649993527370045397439045141915789684564671727622190219736431854827826534507252239329984466336105449175635758625912854035937828359802373913302803671625324946958065511617 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G006082P01AtanSeries.hi) = q11EdgeS005G006082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G006082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_2415209f4f3ef144 : q11EdgeS005G006082P01AtanPositive.lo = N3.frac (127649993527188154006484077818361866670850213080065824393818398528816911359825009291821118833597571111912709060435712122241846785122219185296180436209516210471165715895103) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G006082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8b4efbe0986b0553 : q11EdgeS005G006082P01AtanPositive.hi = N3.frac (127649993527370045397439045141915789684564671727622190219736431854827826534507252239329984466336105449175635758625912854035937828359802373913302803671625324946958065511617) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G006082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P01AtanPositive_exact : atanP q11EdgeS005G006082P01AtanMagnitude = q11EdgeS005G006082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G006082P01AtanMagnitude q11EdgeS005G006082P01AtanReduced q11EdgeS005G006082P01AtanShifted q11EdgeS005G006082P01AtanPositive
    q11EdgeS005G006082P01AtanReduced_exact q11EdgeS005G006082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082P01AtanMagnitude = N3.frac (3945443108717132947823) (5318252907925000000000) := by simp only [q11EdgeS005G006082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (5318252907925000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (3945443108717132947823 : Int) * 1 ≤ (1 : Int) * 5318252907925000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G006082P01AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G006082P01AtanShifted.lo = N3.frac (127649993527188154006484077818361866670850213080065824393818398528816911359825009291821118833597571111912709060435712122241846785122219185296180436209516210471165715895103) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3fda8277eadd671b
  have hBridge10 : q11EdgeS005G006082P01AtanShifted.hi = N3.frac (127649993527370045397439045141915789684564671727622190219736431854827826534507252239329984466336105449175635758625912854035937828359802373913302803671625324946958065511617) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_156cf515e6bfecce
  have hBridge11 : q11EdgeS005G006082P01AtanPositive.lo = N3.frac (127649993527188154006484077818361866670850213080065824393818398528816911359825009291821118833597571111912709060435712122241846785122219185296180436209516210471165715895103) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2415209f4f3ef144
  have hBridge12 : q11EdgeS005G006082P01AtanPositive.hi = N3.frac (127649993527370045397439045141915789684564671727622190219736431854827826534507252239329984466336105449175635758625912854035937828359802373913302803671625324946958065511617) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8b4efbe0986b0553
  have hInt13 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt14 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt15 : (127649993527188154006484077818361866670850213080065824393818398528816911359825009291821118833597571111912709060435712122241846785122219185296180436209516210471165715895103 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (127649993527188154006484077818361866670850213080065824393818398528816911359825009291821118833597571111912709060435712122241846785122219185296180436209516210471165715895103 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G006082P01AtanShifted.lo = q11EdgeS005G006082P01AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt19 : (127649993527370045397439045141915789684564671727622190219736431854827826534507252239329984466336105449175635758625912854035937828359802373913302803671625324946958065511617 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (127649993527370045397439045141915789684564671727622190219736431854827826534507252239329984466336105449175635758625912854035937828359802373913302803671625324946958065511617 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G006082P01AtanShifted.hi = q11EdgeS005G006082P01AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G006082P01AtanValue_exact : atanI q11EdgeS005G006082P01AtanArgument = q11EdgeS005G006082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G006082P01AtanArgument q11EdgeS005G006082P01AtanMagnitude q11EdgeS005G006082P01AtanPositive q11EdgeS005G006082P01AtanValue
    q11EdgeS005G006082P01AtanMagnitude_exact q11EdgeS005G006082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082P01AtanArgument = N3.frac (3945443108717132947823) (5318252907925000000000) := by simp only [q11EdgeS005G006082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (5318252907925000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 5318252907925000000000 ≤ (3945443108717132947823 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G006082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G006082P01AtanPositive.lo = N3.frac (127649993527188154006484077818361866670850213080065824393818398528816911359825009291821118833597571111912709060435712122241846785122219185296180436209516210471165715895103) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2415209f4f3ef144
  have hBridge10 : q11EdgeS005G006082P01AtanPositive.hi = N3.frac (127649993527370045397439045141915789684564671727622190219736431854827826534507252239329984466336105449175635758625912854035937828359802373913302803671625324946958065511617) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8b4efbe0986b0553
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (701792388289 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) ≤ (127649993527188154006484077818361866670850213080065824393818398528816911359825009291821118833597571111912709060435712122241846785122219185296180436209516210471165715895103 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 50660852485662032915228342360428437692311705666609621752730020073177347389768216542697942305413319066882300941095869264259333469797548220921491133314432196069056397180928 rfl
  have hInt13 : (127649993527188154006484077818361866670850213080065824393818398528816911359825009291821118833597571111912709060435712122241846785122219185296180436209516210471165715895103 : Int) * 1099511627776 < ((701792388289 : Int)+1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 149330846641781693396002302569040968519166485745079090055911011388262467685981248144689347881246230573500851574265924624914645644120376488940682701949567803930943602819071 rfl
  have hBridge14 : (rdn q11EdgeS005G006082P01AtanPositive.lo) = N3.frac (701792388289) 1099511627776 := root129_rdn_cert (701792388289 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((701792388291 : Int)-1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) < (127649993527370045397439045141915789684564671727622190219736431854827826534507252239329984466336105449175635758625912854035937828359802373913302803671625324946958065511617 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 50660852705555231637661655550731031122172788220996381778965613070069859092187727898920737883183675851375828292841515183582443172504272184301727757454803470290053907873791 rfl
  have hInt17 : (127649993527370045397439045141915789684564671727622190219736431854827826534507252239329984466336105449175635758625912854035937828359802373913302803671625324946958065511617 : Int) * 1099511627776 ≤ (701792388291 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 149330846421888494673568989378738375089305403190692330029675418391369955983561736788466552303475873789007324222520278705591535941413652525560446077809196529709946092126208 rfl
  have hBridge18 : (rup q11EdgeS005G006082P01AtanPositive.hi) = N3.frac (701792388291) 1099511627776 := root129_rup_cert (701792388291 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G006082P01AtanValue.lo = N3.frac (701792388289) (1099511627776) := by simp only [q11EdgeS005G006082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G006082P01AtanValue.hi = N3.frac (701792388291) (1099511627776) := by simp only [q11EdgeS005G006082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (701792388289 : Int) * 1099511627776 = (701792388289 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G006082P01AtanPositive.lo) = q11EdgeS005G006082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (701792388291 : Int) * 1099511627776 = (701792388291 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G006082P01AtanPositive.hi) = q11EdgeS005G006082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G006082P01 : EV := ⟨⟨((197745464219 : Rat) / 1099511627776), ((197745464223 : Rat) / 1099511627776)⟩, ⟨((193479824405 : Rat) / 549755813888), ((386959648811 : Rat) / 1099511627776)⟩, ⟨((701792388289 : Rat) / 1099511627776), ((701792388291 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G006082P01AtU_exact : edge q11EdgeS005G006082P01U q11EdgeS005G006082Y = q11EdgeS005G006082P01 := by
  refine q11Edge082_exact q11EdgeS005G006082P01U q11EdgeS005G006082Y q11EdgeS005G006082P01LogArgument q11EdgeS005G006082P01AtanArgument q11EdgeS005G006082P01LogValue q11EdgeS005G006082P01AtanValue q11EdgeS005G006082P01
    q11EdgeS005G006082P01LogArgument_exact q11EdgeS005G006082P01AtanArgument_exact q11EdgeS005G006082P01LogValue_exact q11EdgeS005G006082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082P01U = N3.frac (3945443108717132947823) (4657381742732039322500) := by simp only [q11EdgeS005G006082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G006082Y = N3.frac (2127301163170000000) (1862952697092815729) := by simp only [q11EdgeS005G006082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (4657381742732039322500 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 4657381742732039322500 ≤ (3945443108717132947823 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G006082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (1862952697092815729 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 1862952697092815729 ≤ (2127301163170000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G006082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G006082P01LogValue.lo = N3.frac (193479824405) (274877906944) := by simp only [q11EdgeS005G006082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G006082P01LogValue.hi = N3.frac (386959648811) (549755813888) := by simp only [q11EdgeS005G006082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (193479824405 : Int) * (549755813888 : Int) = (193479824405 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P01LogValue.lo) = N3.frac (193479824405) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (386959648811 : Int) * (1099511627776 : Int) = (386959648811 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P01LogValue.hi) = N3.frac (386959648811) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G006082P01AtanValue.lo = N3.frac (701792388289) (1099511627776) := by simp only [q11EdgeS005G006082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G006082P01AtanValue.hi = N3.frac (701792388291) (1099511627776) := by simp only [q11EdgeS005G006082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((193479824405 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-356275989483 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P01LogValue.lo) - (1 : Rat)) = N3.frac (-356275989483) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (4657381742732039322500 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (2560422690562764106435007610880000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3945443108717132947823 : Int) * (-356275989483 : Int) * (2560422690562764106435007610880000 : Int) = (-1405666647507080083740499935745509 : Int) * 4657381742732039322500 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G006082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P01LogValue.lo) - (1 : Rat))) = N3.frac (-1405666647507080083740499935745509) (2560422690562764106435007610880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1862952697092815729 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (16002641816017275665218797568 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (2127301163170000000 : Int) * (701792388289 : Int) * (16002641816017275665218797568 : Int) = (11663466905555015516532265625 : Int) * 1862952697092815729 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G006082Y * q11EdgeS005G006082P01AtanValue.lo) = N3.frac (11663466905555015516532265625) (16002641816017275665218797568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2560422690562764106435007610880000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (16002641816017275665218797568 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (2560422690562764106435007610880000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-1405666647507080083740499935745509 : Int) * 16002641816017275665218797568 + (11663466905555015516532265625 : Int) * 2560422690562764106435007610880000) * (2560422690562764106435007610880000 : Int) = (460488057381722398904662564254491 : Int) * 2560422690562764106435007610880000 * 16002641816017275665218797568 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G006082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G006082Y * q11EdgeS005G006082P01AtanValue.lo)) = N3.frac (460488057381722398904662564254491) (2560422690562764106435007610880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((386959648811 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-712551978965 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P01LogValue.hi) - (1 : Rat)) = N3.frac (-712551978965) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (4657381742732039322500 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (1024169076225105642574003044352000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (3945443108717132947823 : Int) * (-712551978965 : Int) * (1024169076225105642574003044352000 : Int) = (-562266659002042944874456547708639 : Int) * 4657381742732039322500 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G006082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P01LogValue.hi) - (1 : Rat))) = N3.frac (-562266659002042944874456547708639) (1024169076225105642574003044352000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1862952697092815729 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (16002641816017275665218797568 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (2127301163170000000 : Int) * (701792388291 : Int) * (16002641816017275665218797568 : Int) = (11663466905588254597206796875 : Int) * 1862952697092815729 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G006082Y * q11EdgeS005G006082P01AtanValue.hi) = N3.frac (11663466905588254597206796875) (16002641816017275665218797568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1024169076225105642574003044352000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (16002641816017275665218797568 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1024169076225105642574003044352000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-562266659002042944874456547708639 : Int) * 16002641816017275665218797568 + (11663466905588254597206796875 : Int) * 1024169076225105642574003044352000) * (1024169076225105642574003044352000 : Int) = (184195222955605349346778452291361 : Int) * 1024169076225105642574003044352000 * 16002641816017275665218797568 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G006082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G006082Y * q11EdgeS005G006082P01AtanValue.hi)) = N3.frac (184195222955605349346778452291361) (1024169076225105642574003044352000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2560422690562764106435007610880000 : Nat) := by decide +kernel
  have hInt79 : (197745464219 : Int) * 2560422690562764106435007610880000 ≤ (460488057381722398904662564254491 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (460488057381722398904662564254491 : Int) * 1099511627776 < ((197745464219 : Int)+1) * 2560422690562764106435007610880000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G006082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G006082Y * q11EdgeS005G006082P01AtanValue.lo))) = N3.frac (197745464219) 1099511627776 := root129_rdn_cert (197745464219 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1024169076225105642574003044352000 : Nat) := by decide +kernel
  have hInt83 : ((197745464223 : Int)-1) * 1024169076225105642574003044352000 < (184195222955605349346778452291361 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (184195222955605349346778452291361 : Int) * 1099511627776 ≤ (197745464223 : Int) * 1024169076225105642574003044352000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G006082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G006082Y * q11EdgeS005G006082P01AtanValue.hi))) = N3.frac (197745464223) 1099511627776 := root129_rup_cert (197745464223 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G006082P01.g.lo = N3.frac (197745464219) (1099511627776) := by simp only [q11EdgeS005G006082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (197745464219 : Int) * 1099511627776 = (197745464219 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G006082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G006082Y * q11EdgeS005G006082P01AtanValue.lo))) = q11EdgeS005G006082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G006082P01.g.hi = N3.frac (197745464223) (1099511627776) := by simp only [q11EdgeS005G006082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (197745464223 : Int) * 1099511627776 = (197745464223 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G006082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G006082Y * q11EdgeS005G006082P01AtanValue.hi))) = q11EdgeS005G006082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G006082P01.l.lo = N3.frac (193479824405) (549755813888) := by simp only [q11EdgeS005G006082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (193479824405 : Int) * 549755813888 = (193479824405 : Int) * 549755813888 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P01LogValue.lo) = q11EdgeS005G006082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G006082P01.l.hi = N3.frac (386959648811) (1099511627776) := by simp only [q11EdgeS005G006082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (386959648811 : Int) * 1099511627776 = (386959648811 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P01LogValue.hi) = q11EdgeS005G006082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G006082P01.a.lo = N3.frac (701792388289) (1099511627776) := by simp only [q11EdgeS005G006082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (701792388289 : Int) * 1099511627776 = (701792388289 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G006082P01AtanValue.lo = q11EdgeS005G006082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G006082P01.a.hi = N3.frac (701792388291) (1099511627776) := by simp only [q11EdgeS005G006082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (701792388291 : Int) * 1099511627776 = (701792388291 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G006082P01AtanValue.hi = q11EdgeS005G006082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G006082P01_exact : edge (q11EdgeS005G006082X - pinnedEdge 1) q11EdgeS005G006082Y = q11EdgeS005G006082P01 := by
  rw [q11EdgeS005G006082P01U_exact]
  exact q11EdgeS005G006082P01AtU_exact

end Li2Lean.P0.Q11Data
end
