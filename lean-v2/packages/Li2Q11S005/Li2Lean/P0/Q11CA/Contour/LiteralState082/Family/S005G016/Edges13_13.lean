/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G016.Coordinates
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

def q11EdgeS005G016082F04U : Rat := ((859185439268984122229 : Rat) / 168135417552297605000)
def q11EdgeS005G016082F04LogArgument : Rat := ((769175316211137396874083505073305611928441 : Rat) / 28269518635485465554585214488736025000000)
def q11EdgeS005G016082F04AtanArgument : Rat := ((859185439268984122229 : Rat) / 175999139655000000000)
theorem q11EdgeS005G016082F04U_exact : q11EdgeS005G016082X + frequencyEdge 4 = q11EdgeS005G016082F04U := by
  have hBridge1 : q11EdgeS005G016082X = N3.frac (102576060283644899729) (168135417552297605000) := by simp only [q11EdgeS005G016082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((102576060283644899729 : Int) * 2 + (9 : Int) * 168135417552297605000) * (168135417552297605000 : Int) = (859185439268984122229 : Int) * 168135417552297605000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G016082X + frequencyEdge 4) = N3.frac (859185439268984122229) (168135417552297605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G016082F04U = N3.frac (859185439268984122229) (168135417552297605000) := by simp only [q11EdgeS005G016082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (859185439268984122229 : Int) * 168135417552297605000 = (859185439268984122229 : Int) * 168135417552297605000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G016082X + frequencyEdge 4) = q11EdgeS005G016082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G016082F04LogArgument_exact : q11EdgeS005G016082F04U ^ 2 + q11EdgeS005G016082Y ^ 2 = q11EdgeS005G016082F04LogArgument := by
  have hBridge1 : q11EdgeS005G016082F04U = N3.frac (859185439268984122229) (168135417552297605000) := by simp only [q11EdgeS005G016082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (28269518635485465554585214488736025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (859185439268984122229 : Int) * (859185439268984122229 : Int) * (28269518635485465554585214488736025000000 : Int) = (738199619051837203355058505073305611928441 : Int) * 168135417552297605000 * 168135417552297605000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082F04U * q11EdgeS005G016082F04U) = N3.frac (738199619051837203355058505073305611928441) (28269518635485465554585214488736025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082F04U ^ 2) = (q11EdgeS005G016082F04U * q11EdgeS005G016082F04U) := pow_two q11EdgeS005G016082F04U
  have hBridge8 : (q11EdgeS005G016082F04U ^ 2) = N3.frac (738199619051837203355058505073305611928441) (28269518635485465554585214488736025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082Y = N3.frac (35199827931000000) (33627083510459521) := by simp only [q11EdgeS005G016082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1130780745419418622183408579549441 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (35199827931000000 : Int) * (35199827931000000 : Int) * (1130780745419418622183408579549441 : Int) = (1239027886372007740761000000000000 : Int) * 33627083510459521 * 33627083510459521 := by decide +kernel
  have hBridge14 : (q11EdgeS005G016082Y * q11EdgeS005G016082Y) = N3.frac (1239027886372007740761000000000000) (1130780745419418622183408579549441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G016082Y ^ 2) = (q11EdgeS005G016082Y * q11EdgeS005G016082Y) := pow_two q11EdgeS005G016082Y
  have hBridge16 : (q11EdgeS005G016082Y ^ 2) = N3.frac (1239027886372007740761000000000000) (1130780745419418622183408579549441) := hBridge15.trans hBridge14
  have hInt17 : (28269518635485465554585214488736025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1130780745419418622183408579549441 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (28269518635485465554585214488736025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((738199619051837203355058505073305611928441 : Int) * 1130780745419418622183408579549441 + (1239027886372007740761000000000000 : Int) * 28269518635485465554585214488736025000000) * (28269518635485465554585214488736025000000 : Int) = (769175316211137396874083505073305611928441 : Int) * 28269518635485465554585214488736025000000 * 1130780745419418622183408579549441 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G016082F04U ^ 2) + (q11EdgeS005G016082Y ^ 2)) = N3.frac (769175316211137396874083505073305611928441) (28269518635485465554585214488736025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G016082F04LogArgument = N3.frac (769175316211137396874083505073305611928441) (28269518635485465554585214488736025000000) := by simp only [q11EdgeS005G016082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (28269518635485465554585214488736025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (28269518635485465554585214488736025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (769175316211137396874083505073305611928441 : Int) * 28269518635485465554585214488736025000000 = (769175316211137396874083505073305611928441 : Int) * 28269518635485465554585214488736025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G016082F04U ^ 2) + (q11EdgeS005G016082Y ^ 2)) = q11EdgeS005G016082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G016082F04AtanArgument_exact : q11EdgeS005G016082F04U / q11EdgeS005G016082Y = q11EdgeS005G016082F04AtanArgument := by
  have hBridge1 : q11EdgeS005G016082F04U = N3.frac (859185439268984122229) (168135417552297605000) := by simp only [q11EdgeS005G016082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082Y = N3.frac (35199827931000000) (33627083510459521) := by simp only [q11EdgeS005G016082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (175999139655000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (35199827931000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (859185439268984122229 : Int) * 33627083510459521 * (175999139655000000000 : Int) = (859185439268984122229 : Int) * 168135417552297605000 * (35199827931000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082F04U / q11EdgeS005G016082Y) = N3.frac (859185439268984122229) (175999139655000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G016082F04AtanArgument = N3.frac (859185439268984122229) (175999139655000000000) := by simp only [q11EdgeS005G016082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (175999139655000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (175999139655000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (859185439268984122229 : Int) * 175999139655000000000 = (859185439268984122229 : Int) * 175999139655000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G016082F04U / q11EdgeS005G016082Y) = q11EdgeS005G016082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G016082F04LogK : Int := 5
def q11EdgeS005G016082F04LogDown : Rat := ((934881947051 : Rat) / 1099511627776)
def q11EdgeS005G016082F04LogUp : Rat := ((233720486763 : Rat) / 274877906944)
def q11EdgeS005G016082F04LogY : Rat := ((-164629680725 : Rat) / 2034393574827)
theorem q11EdgeS005G016082F04LogK_exact : logRed q11EdgeS005G016082F04LogArgument = q11EdgeS005G016082F04LogK := by
  have hBridge1 : q11EdgeS005G016082F04LogArgument = N3.frac (769175316211137396874083505073305611928441) (28269518635485465554585214488736025000000) := by simp only [q11EdgeS005G016082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (28269518635485465554585214488736025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (10505551851570050467098899011381103881161 : Int) * 769175316211137396874083505073305611928441 + (-285841838044623187776573958809003556081076 : Int) * 28269518635485465554585214488736025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G016082F04LogArgument.num = (769175316211137396874083505073305611928441 : Int) ∧ q11EdgeS005G016082F04LogArgument.den = (28269518635485465554585214488736025000000 : Nat) := N3.canonical hInt2 (10505551851570050467098899011381103881161) (-285841838044623187776573958809003556081076) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 769175316211137396874083505073305611928441 := by decide +kernel
  have hInt6 : (769175316211137396874083505073305611928441 : Nat) < 2 ^ (139 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 769175316211137396874083505073305611928441 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 28269518635485465554585214488736025000000 := by decide +kernel
  have hInt9 : (28269518635485465554585214488736025000000 : Nat) < 2 ^ (134 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 28269518635485465554585214488736025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (28269518635485465554585214488736025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (904624596335534897746726863639552800000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (769175316211137396874083505073305611928441 : Int) * 1 * (904624596335534897746726863639552800000000 : Int) = (769175316211137396874083505073305611928441 : Int) * 28269518635485465554585214488736025000000 * (32 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G016082F04LogArgument / pow2z (5 : Int)) = N3.frac (769175316211137396874083505073305611928441) (904624596335534897746726863639552800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (904624596335534897746726863639552800000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (769175316211137396874083505073305611928441 : Int) * 3 ≤ (4 : Int) * 904624596335534897746726863639552800000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G016082F04LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (904624596335534897746726863639552800000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 904624596335534897746726863639552800000000 ≤ (769175316211137396874083505073305611928441 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G016082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 134 = 5 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G016082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G016082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 769175316211137396874083505073305611928441 : Int) - (Nat.log2 28269518635485465554585214488736025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G016082F04LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS005G016082F04LogDown_exact : rdn (q11EdgeS005G016082F04LogArgument / pow2z q11EdgeS005G016082F04LogK) = q11EdgeS005G016082F04LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G016082F04LogK = pow2z (5 : Int) := by simp only [q11EdgeS005G016082F04LogK]
  have hBridge8 : pow2z q11EdgeS005G016082F04LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082F04LogArgument = N3.frac (769175316211137396874083505073305611928441) (28269518635485465554585214488736025000000) := by simp only [q11EdgeS005G016082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (28269518635485465554585214488736025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (904624596335534897746726863639552800000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (769175316211137396874083505073305611928441 : Int) * 1 * (904624596335534897746726863639552800000000 : Int) = (769175316211137396874083505073305611928441 : Int) * 28269518635485465554585214488736025000000 * (32 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082F04LogArgument / pow2z q11EdgeS005G016082F04LogK) = N3.frac (769175316211137396874083505073305611928441) (904624596335534897746726863639552800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (904624596335534897746726863639552800000000 : Nat) := by decide +kernel
  have hInt17 : (934881947051 : Int) * 904624596335534897746726863639552800000000 ≤ (769175316211137396874083505073305611928441 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (769175316211137396874083505073305611928441 : Int) * 1099511627776 < ((934881947051 : Int)+1) * 904624596335534897746726863639552800000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G016082F04LogArgument / pow2z q11EdgeS005G016082F04LogK)) = N3.frac (934881947051) 1099511627776 := root129_rdn_cert (934881947051 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G016082F04LogDown = N3.frac (934881947051) (1099511627776) := by simp only [q11EdgeS005G016082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (934881947051 : Int) * 1099511627776 = (934881947051 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G016082F04LogArgument / pow2z q11EdgeS005G016082F04LogK)) = q11EdgeS005G016082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G016082F04LogUp_exact : rup (q11EdgeS005G016082F04LogArgument / pow2z q11EdgeS005G016082F04LogK) = q11EdgeS005G016082F04LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G016082F04LogK = pow2z (5 : Int) := by simp only [q11EdgeS005G016082F04LogK]
  have hBridge8 : pow2z q11EdgeS005G016082F04LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082F04LogArgument = N3.frac (769175316211137396874083505073305611928441) (28269518635485465554585214488736025000000) := by simp only [q11EdgeS005G016082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (28269518635485465554585214488736025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (904624596335534897746726863639552800000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (769175316211137396874083505073305611928441 : Int) * 1 * (904624596335534897746726863639552800000000 : Int) = (769175316211137396874083505073305611928441 : Int) * 28269518635485465554585214488736025000000 * (32 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082F04LogArgument / pow2z q11EdgeS005G016082F04LogK) = N3.frac (769175316211137396874083505073305611928441) (904624596335534897746726863639552800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (904624596335534897746726863639552800000000 : Nat) := by decide +kernel
  have hInt17 : ((934881947052 : Int)-1) * 904624596335534897746726863639552800000000 < (769175316211137396874083505073305611928441 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (769175316211137396874083505073305611928441 : Int) * 1099511627776 ≤ (934881947052 : Int) * 904624596335534897746726863639552800000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G016082F04LogArgument / pow2z q11EdgeS005G016082F04LogK)) = N3.frac (934881947052) 1099511627776 := root129_rup_cert (934881947052 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G016082F04LogUp = N3.frac (233720486763) (274877906944) := by simp only [q11EdgeS005G016082F04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (934881947052 : Int) * 274877906944 = (233720486763 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G016082F04LogArgument / pow2z q11EdgeS005G016082F04LogK)) = q11EdgeS005G016082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G016082F04LogY_exact : logCoordinate q11EdgeS005G016082F04LogDown = q11EdgeS005G016082F04LogY := by
  have hBridge1 : q11EdgeS005G016082F04LogDown = N3.frac (934881947051) (1099511627776) := by simp only [q11EdgeS005G016082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((934881947051 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-164629680725 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G016082F04LogDown - (1 : Rat)) = N3.frac (-164629680725) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((934881947051 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2034393574827 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G016082F04LogDown + (1 : Rat)) = N3.frac (2034393574827) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2034393574827 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2034393574827 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-164629680725 : Int) * 1099511627776 * (2034393574827 : Int) = (-164629680725 : Int) * 1099511627776 * (2034393574827 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G016082F04LogDown - (1 : Rat)) / (q11EdgeS005G016082F04LogDown + (1 : Rat))) = N3.frac (-164629680725) (2034393574827) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G016082F04LogDown = ((q11EdgeS005G016082F04LogDown - (1 : Rat)) / (q11EdgeS005G016082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G016082F04LogDown = N3.frac (-164629680725) (2034393574827) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G016082F04LogY = N3.frac (-164629680725) (2034393574827) := by simp only [q11EdgeS005G016082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2034393574827 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2034393574827 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-164629680725 : Int) * 2034393574827 = (-164629680725 : Int) * 2034393574827 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G016082F04LogDown = q11EdgeS005G016082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G016082F04LogH0 : Rat := ((31237043992028389946382936455684506085521148404822479181864700516961449033474967010112894538802760622947429608176115300388116 : Rat) / 31168738544098387091250204332626513758637826651828136507642542492741760175127141708845949530864583217625324155423190576379991)
def q11EdgeS005G016082F04LogH1 : Rat := ((2520223586713870089603129768386444948114473433312908426032576792128518058958649991445784373336547493 : Rat) / 7530941513996720221087112097321345598890420132329418837086738988737427214389761748818361846801886479)
def q11EdgeS005G016082F04LogH2 : Rat := ((1828169143656844265430703452179588604482543906312369998048175322021474572576 : Rat) / 9098071134158535164662795311927424564967539828162816095869462831849563534755)
def q11EdgeS005G016082F04LogH3 : Rat := ((63129087996554739991644443331450455236698948134317 : Rat) / 439652323462433005038458832028448737256677831222719)
def q11EdgeS005G016082F04LogH4 : Rat := ((1695194658379693476207772 : Rat) / 15175443130090394976293073)
def q11EdgeS005G016082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G016082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G016082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G016082F04LogP1 : Rat := ((27102931775615436525625 : Rat) / 4138757217297380448079929)
def q11EdgeS005G016082F04LogP2 : Rat := ((734568910833664918957093590585823371281640625 : Rat) / 17129311303731156040459435014095405347662772645041)
def q11EdgeS005G016082F04LogP3 : Rat := ((19908971074812959210020622897945753991884895513444856684599853515625 : Rat) / 70894060785650923361008794638395516090656154505164800747034775313113482089)
def q11EdgeS005G016082F04LogP4 : Rat := ((539591484763356762342098348308966494933900280540386160487073176081974461775415191650390625 : Rat) / 293413305740131956665731640155377101255470914246600733912470350210549112248951756447468643381891681)
def q11EdgeS005G016082F04LogP5 : Rat := ((14624511198244294658382376155686275378109703871816099992521333116888313618004447524544127656065769290924072265625 : Rat) / 1214366436783054042516241727245188847739136103317979344453605551665263383446512014630361670033685060426960681380124308170649)
def q11EdgeS005G016082F04LogP6 : Rat := ((396367129257739076269945847114485495740757037909485922774851812637406982020728948648517160469544279841450849329303183615207672119140625 : Rat) / 5025967854679568016868891673249894610797012431354793438662905292136337501637425343174991313095742443601200237722026052700478781685342615898523803921)
theorem q11EdgeS005G016082F04LogH6_exact : hsum (q11EdgeS005G016082F04LogY ^ 2) 6 0 = q11EdgeS005G016082F04LogH6 := by
  have hBridge1 : q11EdgeS005G016082F04LogY = N3.frac (-164629680725) (2034393574827) := by simp only [q11EdgeS005G016082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2034393574827 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2034393574827 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4138757217297380448079929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-164629680725 : Int) * (-164629680725 : Int) * (4138757217297380448079929 : Int) = (27102931775615436525625 : Int) * 2034393574827 * 2034393574827 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082F04LogY * q11EdgeS005G016082F04LogY) = N3.frac (27102931775615436525625) (4138757217297380448079929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082F04LogY ^ 2) = (q11EdgeS005G016082F04LogY * q11EdgeS005G016082F04LogY) := pow_two q11EdgeS005G016082F04LogY
  have hBridge8 : (q11EdgeS005G016082F04LogY ^ 2) = N3.frac (27102931775615436525625) (4138757217297380448079929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082F04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G016082F04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G016082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G016082F04LogH5_exact : hsum (q11EdgeS005G016082F04LogY ^ 2) 5 1 = q11EdgeS005G016082F04LogH5 := by
  have hBridge1 : q11EdgeS005G016082F04LogY = N3.frac (-164629680725) (2034393574827) := by simp only [q11EdgeS005G016082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2034393574827 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2034393574827 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4138757217297380448079929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-164629680725 : Int) * (-164629680725 : Int) * (4138757217297380448079929 : Int) = (27102931775615436525625 : Int) * 2034393574827 * 2034393574827 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082F04LogY * q11EdgeS005G016082F04LogY) = N3.frac (27102931775615436525625) (4138757217297380448079929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082F04LogY ^ 2) = (q11EdgeS005G016082F04LogY * q11EdgeS005G016082F04LogY) := pow_two q11EdgeS005G016082F04LogY
  have hBridge8 : (q11EdgeS005G016082F04LogY ^ 2) = N3.frac (27102931775615436525625) (4138757217297380448079929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082F04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G016082F04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G016082F04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G016082F04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4138757217297380448079929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (27102931775615436525625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4138757217297380448079929 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G016082F04LogY ^ 2) * q11EdgeS005G016082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G016082F04LogY ^ 2) * q11EdgeS005G016082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G016082F04LogY ^ 2) * q11EdgeS005G016082F04LogH6)) = q11EdgeS005G016082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G016082F04LogY ^ 2) 5 0 q11EdgeS005G016082F04LogH6 q11EdgeS005G016082F04LogH5 q11EdgeS005G016082F04LogH6_exact hBridge32
theorem q11EdgeS005G016082F04LogH4_exact : hsum (q11EdgeS005G016082F04LogY ^ 2) 4 2 = q11EdgeS005G016082F04LogH4 := by
  have hBridge1 : q11EdgeS005G016082F04LogY = N3.frac (-164629680725) (2034393574827) := by simp only [q11EdgeS005G016082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2034393574827 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2034393574827 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4138757217297380448079929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-164629680725 : Int) * (-164629680725 : Int) * (4138757217297380448079929 : Int) = (27102931775615436525625 : Int) * 2034393574827 * 2034393574827 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082F04LogY * q11EdgeS005G016082F04LogY) = N3.frac (27102931775615436525625) (4138757217297380448079929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082F04LogY ^ 2) = (q11EdgeS005G016082F04LogY * q11EdgeS005G016082F04LogY) := pow_two q11EdgeS005G016082F04LogY
  have hBridge8 : (q11EdgeS005G016082F04LogY ^ 2) = N3.frac (27102931775615436525625) (4138757217297380448079929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082F04LogH4 = N3.frac (1695194658379693476207772) (15175443130090394976293073) := by simp only [q11EdgeS005G016082F04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G016082F04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G016082F04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4138757217297380448079929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (45526329390271184928879219 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (27102931775615436525625 : Int) * (1 : Int) * (45526329390271184928879219 : Int) = (27102931775615436525625 : Int) * 4138757217297380448079929 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G016082F04LogY ^ 2) * q11EdgeS005G016082F04LogH5) = N3.frac (27102931775615436525625) (45526329390271184928879219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (45526329390271184928879219 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (15175443130090394976293073 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 45526329390271184928879219 + (27102931775615436525625 : Int) * 9) * (15175443130090394976293073 : Int) = (1695194658379693476207772 : Int) * 9 * 45526329390271184928879219 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G016082F04LogY ^ 2) * q11EdgeS005G016082F04LogH5)) = N3.frac (1695194658379693476207772) (15175443130090394976293073) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15175443130090394976293073 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (15175443130090394976293073 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1695194658379693476207772 : Int) * 15175443130090394976293073 = (1695194658379693476207772 : Int) * 15175443130090394976293073 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G016082F04LogY ^ 2) * q11EdgeS005G016082F04LogH5)) = q11EdgeS005G016082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G016082F04LogY ^ 2) 4 1 q11EdgeS005G016082F04LogH5 q11EdgeS005G016082F04LogH4 q11EdgeS005G016082F04LogH5_exact hBridge32
theorem q11EdgeS005G016082F04LogH3_exact : hsum (q11EdgeS005G016082F04LogY ^ 2) 3 3 = q11EdgeS005G016082F04LogH3 := by
  have hBridge1 : q11EdgeS005G016082F04LogY = N3.frac (-164629680725) (2034393574827) := by simp only [q11EdgeS005G016082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2034393574827 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2034393574827 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4138757217297380448079929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-164629680725 : Int) * (-164629680725 : Int) * (4138757217297380448079929 : Int) = (27102931775615436525625 : Int) * 2034393574827 * 2034393574827 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082F04LogY * q11EdgeS005G016082F04LogY) = N3.frac (27102931775615436525625) (4138757217297380448079929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082F04LogY ^ 2) = (q11EdgeS005G016082F04LogY * q11EdgeS005G016082F04LogY) := pow_two q11EdgeS005G016082F04LogY
  have hBridge8 : (q11EdgeS005G016082F04LogY ^ 2) = N3.frac (27102931775615436525625) (4138757217297380448079929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082F04LogH3 = N3.frac (63129087996554739991644443331450455236698948134317) (439652323462433005038458832028448737256677831222719) := by simp only [q11EdgeS005G016082F04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G016082F04LogH4 = N3.frac (1695194658379693476207772) (15175443130090394976293073) := by simp only [q11EdgeS005G016082F04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4138757217297380448079929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (15175443130090394976293073 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (62807474780347572148351261718349819608096833031817 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (27102931775615436525625 : Int) * (1695194658379693476207772 : Int) * (62807474780347572148351261718349819608096833031817 : Int) = (45944745172452549041883087585805089800302157500 : Int) * 4138757217297380448079929 * 15175443130090394976293073 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G016082F04LogY ^ 2) * q11EdgeS005G016082F04LogH4) = N3.frac (45944745172452549041883087585805089800302157500) (62807474780347572148351261718349819608096833031817) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (62807474780347572148351261718349819608096833031817 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (439652323462433005038458832028448737256677831222719 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 62807474780347572148351261718349819608096833031817 + (45944745172452549041883087585805089800302157500 : Int) * 7) * (439652323462433005038458832028448737256677831222719 : Int) = (63129087996554739991644443331450455236698948134317 : Int) * 7 * 62807474780347572148351261718349819608096833031817 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G016082F04LogY ^ 2) * q11EdgeS005G016082F04LogH4)) = N3.frac (63129087996554739991644443331450455236698948134317) (439652323462433005038458832028448737256677831222719) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (439652323462433005038458832028448737256677831222719 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (439652323462433005038458832028448737256677831222719 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (63129087996554739991644443331450455236698948134317 : Int) * 439652323462433005038458832028448737256677831222719 = (63129087996554739991644443331450455236698948134317 : Int) * 439652323462433005038458832028448737256677831222719 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G016082F04LogY ^ 2) * q11EdgeS005G016082F04LogH4)) = q11EdgeS005G016082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G016082F04LogY ^ 2) 3 2 q11EdgeS005G016082F04LogH4 q11EdgeS005G016082F04LogH3 q11EdgeS005G016082F04LogH4_exact hBridge32
theorem q11EdgeS005G016082F04LogH2_exact : hsum (q11EdgeS005G016082F04LogY ^ 2) 2 4 = q11EdgeS005G016082F04LogH2 := by
  have hBridge1 : q11EdgeS005G016082F04LogY = N3.frac (-164629680725) (2034393574827) := by simp only [q11EdgeS005G016082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2034393574827 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2034393574827 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4138757217297380448079929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-164629680725 : Int) * (-164629680725 : Int) * (4138757217297380448079929 : Int) = (27102931775615436525625 : Int) * 2034393574827 * 2034393574827 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082F04LogY * q11EdgeS005G016082F04LogY) = N3.frac (27102931775615436525625) (4138757217297380448079929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082F04LogY ^ 2) = (q11EdgeS005G016082F04LogY * q11EdgeS005G016082F04LogY) := pow_two q11EdgeS005G016082F04LogY
  have hBridge8 : (q11EdgeS005G016082F04LogY ^ 2) = N3.frac (27102931775615436525625) (4138757217297380448079929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082F04LogH2 = N3.frac (1828169143656844265430703452179588604482543906312369998048175322021474572576) (9098071134158535164662795311927424564967539828162816095869462831849563534755) := by simp only [q11EdgeS005G016082F04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G016082F04LogH3 = N3.frac (63129087996554739991644443331450455236698948134317) (439652323462433005038458832028448737256677831222719) := by simp only [q11EdgeS005G016082F04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4138757217297380448079929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (439652323462433005038458832028448737256677831222719 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1819614226831707032932559062385484912993507965632563219173892566369912706951 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (27102931775615436525625 : Int) * (63129087996554739991644443331450455236698948134317 : Int) * (1819614226831707032932559062385484912993507965632563219173892566369912706951 : Int) = (1710983365027446499628877958820738297807188135961355774856551130312373125 : Int) * 4138757217297380448079929 * 439652323462433005038458832028448737256677831222719 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G016082F04LogY ^ 2) * q11EdgeS005G016082F04LogH3) = N3.frac (1710983365027446499628877958820738297807188135961355774856551130312373125) (1819614226831707032932559062385484912993507965632563219173892566369912706951) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1819614226831707032932559062385484912993507965632563219173892566369912706951 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (9098071134158535164662795311927424564967539828162816095869462831849563534755 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1819614226831707032932559062385484912993507965632563219173892566369912706951 + (1710983365027446499628877958820738297807188135961355774856551130312373125 : Int) * 5) * (9098071134158535164662795311927424564967539828162816095869462831849563534755 : Int) = (1828169143656844265430703452179588604482543906312369998048175322021474572576 : Int) * 5 * 1819614226831707032932559062385484912993507965632563219173892566369912706951 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G016082F04LogY ^ 2) * q11EdgeS005G016082F04LogH3)) = N3.frac (1828169143656844265430703452179588604482543906312369998048175322021474572576) (9098071134158535164662795311927424564967539828162816095869462831849563534755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9098071134158535164662795311927424564967539828162816095869462831849563534755 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (9098071134158535164662795311927424564967539828162816095869462831849563534755 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1828169143656844265430703452179588604482543906312369998048175322021474572576 : Int) * 9098071134158535164662795311927424564967539828162816095869462831849563534755 = (1828169143656844265430703452179588604482543906312369998048175322021474572576 : Int) * 9098071134158535164662795311927424564967539828162816095869462831849563534755 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G016082F04LogY ^ 2) * q11EdgeS005G016082F04LogH3)) = q11EdgeS005G016082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G016082F04LogY ^ 2) 2 3 q11EdgeS005G016082F04LogH3 q11EdgeS005G016082F04LogH2 q11EdgeS005G016082F04LogH3_exact hBridge32
theorem q11EdgeS005G016082F04LogH1_exact : hsum (q11EdgeS005G016082F04LogY ^ 2) 1 5 = q11EdgeS005G016082F04LogH1 := by
  have hBridge1 : q11EdgeS005G016082F04LogY = N3.frac (-164629680725) (2034393574827) := by simp only [q11EdgeS005G016082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2034393574827 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2034393574827 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4138757217297380448079929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-164629680725 : Int) * (-164629680725 : Int) * (4138757217297380448079929 : Int) = (27102931775615436525625 : Int) * 2034393574827 * 2034393574827 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082F04LogY * q11EdgeS005G016082F04LogY) = N3.frac (27102931775615436525625) (4138757217297380448079929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082F04LogY ^ 2) = (q11EdgeS005G016082F04LogY * q11EdgeS005G016082F04LogY) := pow_two q11EdgeS005G016082F04LogY
  have hBridge8 : (q11EdgeS005G016082F04LogY ^ 2) = N3.frac (27102931775615436525625) (4138757217297380448079929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082F04LogH1 = N3.frac (2520223586713870089603129768386444948114473433312908426032576792128518058958649991445784373336547493) (7530941513996720221087112097321345598890420132329418837086738988737427214389761748818361846801886479) := by simp only [q11EdgeS005G016082F04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G016082F04LogH2 = N3.frac (1828169143656844265430703452179588604482543906312369998048175322021474572576) (9098071134158535164662795311927424564967539828162816095869462831849563534755) := by simp only [q11EdgeS005G016082F04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4138757217297380448079929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (9098071134158535164662795311927424564967539828162816095869462831849563534755 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7530941513996720221087112097321345598890420132329418837086738988737427214389761748818361846801886479 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (27102931775615436525625 : Int) * (1828169143656844265430703452179588604482543906312369998048175322021474572576 : Int) * (7530941513996720221087112097321345598890420132329418837086738988737427214389761748818361846801886479 : Int) = (9909748714963349240759069279329748484333389203102147003663795882708987495396075172997091069252000 : Int) * 4138757217297380448079929 * 9098071134158535164662795311927424564967539828162816095869462831849563534755 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G016082F04LogY ^ 2) * q11EdgeS005G016082F04LogH2) = N3.frac (9909748714963349240759069279329748484333389203102147003663795882708987495396075172997091069252000) (7530941513996720221087112097321345598890420132329418837086738988737427214389761748818361846801886479) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (7530941513996720221087112097321345598890420132329418837086738988737427214389761748818361846801886479 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (7530941513996720221087112097321345598890420132329418837086738988737427214389761748818361846801886479 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 7530941513996720221087112097321345598890420132329418837086738988737427214389761748818361846801886479 + (9909748714963349240759069279329748484333389203102147003663795882708987495396075172997091069252000 : Int) * 3) * (7530941513996720221087112097321345598890420132329418837086738988737427214389761748818361846801886479 : Int) = (2520223586713870089603129768386444948114473433312908426032576792128518058958649991445784373336547493 : Int) * 3 * 7530941513996720221087112097321345598890420132329418837086738988737427214389761748818361846801886479 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G016082F04LogY ^ 2) * q11EdgeS005G016082F04LogH2)) = N3.frac (2520223586713870089603129768386444948114473433312908426032576792128518058958649991445784373336547493) (7530941513996720221087112097321345598890420132329418837086738988737427214389761748818361846801886479) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7530941513996720221087112097321345598890420132329418837086738988737427214389761748818361846801886479 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (7530941513996720221087112097321345598890420132329418837086738988737427214389761748818361846801886479 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2520223586713870089603129768386444948114473433312908426032576792128518058958649991445784373336547493 : Int) * 7530941513996720221087112097321345598890420132329418837086738988737427214389761748818361846801886479 = (2520223586713870089603129768386444948114473433312908426032576792128518058958649991445784373336547493 : Int) * 7530941513996720221087112097321345598890420132329418837086738988737427214389761748818361846801886479 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G016082F04LogY ^ 2) * q11EdgeS005G016082F04LogH2)) = q11EdgeS005G016082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G016082F04LogY ^ 2) 1 4 q11EdgeS005G016082F04LogH2 q11EdgeS005G016082F04LogH1 q11EdgeS005G016082F04LogH2_exact hBridge32
theorem q11EdgeS005G016082F04LogH0_exact : hsum (q11EdgeS005G016082F04LogY ^ 2) 0 6 = q11EdgeS005G016082F04LogH0 := by
  have hBridge1 : q11EdgeS005G016082F04LogY = N3.frac (-164629680725) (2034393574827) := by simp only [q11EdgeS005G016082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2034393574827 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2034393574827 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4138757217297380448079929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-164629680725 : Int) * (-164629680725 : Int) * (4138757217297380448079929 : Int) = (27102931775615436525625 : Int) * 2034393574827 * 2034393574827 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082F04LogY * q11EdgeS005G016082F04LogY) = N3.frac (27102931775615436525625) (4138757217297380448079929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082F04LogY ^ 2) = (q11EdgeS005G016082F04LogY * q11EdgeS005G016082F04LogY) := pow_two q11EdgeS005G016082F04LogY
  have hBridge8 : (q11EdgeS005G016082F04LogY ^ 2) = N3.frac (27102931775615436525625) (4138757217297380448079929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082F04LogH0 = N3.frac (31237043992028389946382936455684506085521148404822479181864700516961449033474967010112894538802760622947429608176115300388116) (31168738544098387091250204332626513758637826651828136507642542492741760175127141708845949530864583217625324155423190576379991) := by simp only [q11EdgeS005G016082F04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G016082F04LogH1 = N3.frac (2520223586713870089603129768386444948114473433312908426032576792128518058958649991445784373336547493) (7530941513996720221087112097321345598890420132329418837086738988737427214389761748818361846801886479) := by simp only [q11EdgeS005G016082F04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4138757217297380448079929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (7530941513996720221087112097321345598890420132329418837086738988737427214389761748818361846801886479 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (31168738544098387091250204332626513758637826651828136507642542492741760175127141708845949530864583217625324155423190576379991 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (27102931775615436525625 : Int) * (2520223586713870089603129768386444948114473433312908426032576792128518058958649991445784373336547493 : Int) * (31168738544098387091250204332626513758637826651828136507642542492741760175127141708845949530864583217625324155423190576379991 : Int) = (68305447930002855132732123057992326883321752994342674222158024219688858347825301266945007938177405322105452752924724008125 : Int) * 4138757217297380448079929 * 7530941513996720221087112097321345598890420132329418837086738988737427214389761748818361846801886479 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G016082F04LogY ^ 2) * q11EdgeS005G016082F04LogH1) = N3.frac (68305447930002855132732123057992326883321752994342674222158024219688858347825301266945007938177405322105452752924724008125) (31168738544098387091250204332626513758637826651828136507642542492741760175127141708845949530864583217625324155423190576379991) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (31168738544098387091250204332626513758637826651828136507642542492741760175127141708845949530864583217625324155423190576379991 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (31168738544098387091250204332626513758637826651828136507642542492741760175127141708845949530864583217625324155423190576379991 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 31168738544098387091250204332626513758637826651828136507642542492741760175127141708845949530864583217625324155423190576379991 + (68305447930002855132732123057992326883321752994342674222158024219688858347825301266945007938177405322105452752924724008125 : Int) * 1) * (31168738544098387091250204332626513758637826651828136507642542492741760175127141708845949530864583217625324155423190576379991 : Int) = (31237043992028389946382936455684506085521148404822479181864700516961449033474967010112894538802760622947429608176115300388116 : Int) * 1 * 31168738544098387091250204332626513758637826651828136507642542492741760175127141708845949530864583217625324155423190576379991 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G016082F04LogY ^ 2) * q11EdgeS005G016082F04LogH1)) = N3.frac (31237043992028389946382936455684506085521148404822479181864700516961449033474967010112894538802760622947429608176115300388116) (31168738544098387091250204332626513758637826651828136507642542492741760175127141708845949530864583217625324155423190576379991) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31168738544098387091250204332626513758637826651828136507642542492741760175127141708845949530864583217625324155423190576379991 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (31168738544098387091250204332626513758637826651828136507642542492741760175127141708845949530864583217625324155423190576379991 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (31237043992028389946382936455684506085521148404822479181864700516961449033474967010112894538802760622947429608176115300388116 : Int) * 31168738544098387091250204332626513758637826651828136507642542492741760175127141708845949530864583217625324155423190576379991 = (31237043992028389946382936455684506085521148404822479181864700516961449033474967010112894538802760622947429608176115300388116 : Int) * 31168738544098387091250204332626513758637826651828136507642542492741760175127141708845949530864583217625324155423190576379991 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G016082F04LogY ^ 2) * q11EdgeS005G016082F04LogH1)) = q11EdgeS005G016082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G016082F04LogY ^ 2) 0 5 q11EdgeS005G016082F04LogH1 q11EdgeS005G016082F04LogH0 q11EdgeS005G016082F04LogH1_exact hBridge32
theorem q11EdgeS005G016082F04LogP0_exact : (q11EdgeS005G016082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G016082F04LogP0 := by
  have hBridge1 : q11EdgeS005G016082F04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G016082F04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G016082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G016082F04LogP1_exact : (q11EdgeS005G016082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G016082F04LogP1 := by
  have hBridge1 : q11EdgeS005G016082F04LogP1 = N3.frac (27102931775615436525625) (4138757217297380448079929) := by simp only [q11EdgeS005G016082F04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082F04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G016082F04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082F04LogY = N3.frac (-164629680725) (2034393574827) := by simp only [q11EdgeS005G016082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2034393574827 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2034393574827 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4138757217297380448079929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-164629680725 : Int) * (-164629680725 : Int) * (4138757217297380448079929 : Int) = (27102931775615436525625 : Int) * 2034393574827 * 2034393574827 := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082F04LogY * q11EdgeS005G016082F04LogY) = N3.frac (27102931775615436525625) (4138757217297380448079929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082F04LogY ^ 2) = (q11EdgeS005G016082F04LogY * q11EdgeS005G016082F04LogY) := pow_two q11EdgeS005G016082F04LogY
  have hBridge10 : (q11EdgeS005G016082F04LogY ^ 2) = N3.frac (27102931775615436525625) (4138757217297380448079929) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4138757217297380448079929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4138757217297380448079929 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (27102931775615436525625 : Int) * (4138757217297380448079929 : Int) = (27102931775615436525625 : Int) * 1 * 4138757217297380448079929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082F04LogP0 * (q11EdgeS005G016082F04LogY ^ 2)) = N3.frac (27102931775615436525625) (4138757217297380448079929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4138757217297380448079929 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4138757217297380448079929 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (27102931775615436525625 : Int) * 4138757217297380448079929 = (27102931775615436525625 : Int) * 4138757217297380448079929 := by decide +kernel
  have hBridge19 : (q11EdgeS005G016082F04LogP0 * (q11EdgeS005G016082F04LogY ^ 2)) = q11EdgeS005G016082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082F04LogY ^ 2) 0 q11EdgeS005G016082F04LogP0 q11EdgeS005G016082F04LogP1 q11EdgeS005G016082F04LogP0_exact hBridge19
theorem q11EdgeS005G016082F04LogP2_exact : (q11EdgeS005G016082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G016082F04LogP2 := by
  have hBridge1 : q11EdgeS005G016082F04LogP2 = N3.frac (734568910833664918957093590585823371281640625) (17129311303731156040459435014095405347662772645041) := by simp only [q11EdgeS005G016082F04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082F04LogP1 = N3.frac (27102931775615436525625) (4138757217297380448079929) := by simp only [q11EdgeS005G016082F04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082F04LogY = N3.frac (-164629680725) (2034393574827) := by simp only [q11EdgeS005G016082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2034393574827 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2034393574827 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4138757217297380448079929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-164629680725 : Int) * (-164629680725 : Int) * (4138757217297380448079929 : Int) = (27102931775615436525625 : Int) * 2034393574827 * 2034393574827 := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082F04LogY * q11EdgeS005G016082F04LogY) = N3.frac (27102931775615436525625) (4138757217297380448079929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082F04LogY ^ 2) = (q11EdgeS005G016082F04LogY * q11EdgeS005G016082F04LogY) := pow_two q11EdgeS005G016082F04LogY
  have hBridge10 : (q11EdgeS005G016082F04LogY ^ 2) = N3.frac (27102931775615436525625) (4138757217297380448079929) := hBridge9.trans hBridge8
  have hInt11 : (4138757217297380448079929 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4138757217297380448079929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (17129311303731156040459435014095405347662772645041 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (27102931775615436525625 : Int) * (27102931775615436525625 : Int) * (17129311303731156040459435014095405347662772645041 : Int) = (734568910833664918957093590585823371281640625 : Int) * 4138757217297380448079929 * 4138757217297380448079929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082F04LogP1 * (q11EdgeS005G016082F04LogY ^ 2)) = N3.frac (734568910833664918957093590585823371281640625) (17129311303731156040459435014095405347662772645041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17129311303731156040459435014095405347662772645041 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (17129311303731156040459435014095405347662772645041 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (734568910833664918957093590585823371281640625 : Int) * 17129311303731156040459435014095405347662772645041 = (734568910833664918957093590585823371281640625 : Int) * 17129311303731156040459435014095405347662772645041 := by decide +kernel
  have hBridge19 : (q11EdgeS005G016082F04LogP1 * (q11EdgeS005G016082F04LogY ^ 2)) = q11EdgeS005G016082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082F04LogY ^ 2) 1 q11EdgeS005G016082F04LogP1 q11EdgeS005G016082F04LogP2 q11EdgeS005G016082F04LogP1_exact hBridge19
theorem q11EdgeS005G016082F04LogP3_exact : (q11EdgeS005G016082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G016082F04LogP3 := by
  have hBridge1 : q11EdgeS005G016082F04LogP3 = N3.frac (19908971074812959210020622897945753991884895513444856684599853515625) (70894060785650923361008794638395516090656154505164800747034775313113482089) := by simp only [q11EdgeS005G016082F04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082F04LogP2 = N3.frac (734568910833664918957093590585823371281640625) (17129311303731156040459435014095405347662772645041) := by simp only [q11EdgeS005G016082F04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082F04LogY = N3.frac (-164629680725) (2034393574827) := by simp only [q11EdgeS005G016082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2034393574827 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2034393574827 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4138757217297380448079929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-164629680725 : Int) * (-164629680725 : Int) * (4138757217297380448079929 : Int) = (27102931775615436525625 : Int) * 2034393574827 * 2034393574827 := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082F04LogY * q11EdgeS005G016082F04LogY) = N3.frac (27102931775615436525625) (4138757217297380448079929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082F04LogY ^ 2) = (q11EdgeS005G016082F04LogY * q11EdgeS005G016082F04LogY) := pow_two q11EdgeS005G016082F04LogY
  have hBridge10 : (q11EdgeS005G016082F04LogY ^ 2) = N3.frac (27102931775615436525625) (4138757217297380448079929) := hBridge9.trans hBridge8
  have hInt11 : (17129311303731156040459435014095405347662772645041 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4138757217297380448079929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (70894060785650923361008794638395516090656154505164800747034775313113482089 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (734568910833664918957093590585823371281640625 : Int) * (27102931775615436525625 : Int) * (70894060785650923361008794638395516090656154505164800747034775313113482089 : Int) = (19908971074812959210020622897945753991884895513444856684599853515625 : Int) * 17129311303731156040459435014095405347662772645041 * 4138757217297380448079929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082F04LogP2 * (q11EdgeS005G016082F04LogY ^ 2)) = N3.frac (19908971074812959210020622897945753991884895513444856684599853515625) (70894060785650923361008794638395516090656154505164800747034775313113482089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (70894060785650923361008794638395516090656154505164800747034775313113482089 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (70894060785650923361008794638395516090656154505164800747034775313113482089 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (19908971074812959210020622897945753991884895513444856684599853515625 : Int) * 70894060785650923361008794638395516090656154505164800747034775313113482089 = (19908971074812959210020622897945753991884895513444856684599853515625 : Int) * 70894060785650923361008794638395516090656154505164800747034775313113482089 := by decide +kernel
  have hBridge19 : (q11EdgeS005G016082F04LogP2 * (q11EdgeS005G016082F04LogY ^ 2)) = q11EdgeS005G016082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082F04LogY ^ 2) 2 q11EdgeS005G016082F04LogP2 q11EdgeS005G016082F04LogP3 q11EdgeS005G016082F04LogP2_exact hBridge19
theorem q11EdgeS005G016082F04LogP4_exact : (q11EdgeS005G016082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G016082F04LogP4 := by
  have hBridge1 : q11EdgeS005G016082F04LogP4 = N3.frac (539591484763356762342098348308966494933900280540386160487073176081974461775415191650390625) (293413305740131956665731640155377101255470914246600733912470350210549112248951756447468643381891681) := by simp only [q11EdgeS005G016082F04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082F04LogP3 = N3.frac (19908971074812959210020622897945753991884895513444856684599853515625) (70894060785650923361008794638395516090656154505164800747034775313113482089) := by simp only [q11EdgeS005G016082F04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082F04LogY = N3.frac (-164629680725) (2034393574827) := by simp only [q11EdgeS005G016082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2034393574827 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2034393574827 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4138757217297380448079929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-164629680725 : Int) * (-164629680725 : Int) * (4138757217297380448079929 : Int) = (27102931775615436525625 : Int) * 2034393574827 * 2034393574827 := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082F04LogY * q11EdgeS005G016082F04LogY) = N3.frac (27102931775615436525625) (4138757217297380448079929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082F04LogY ^ 2) = (q11EdgeS005G016082F04LogY * q11EdgeS005G016082F04LogY) := pow_two q11EdgeS005G016082F04LogY
  have hBridge10 : (q11EdgeS005G016082F04LogY ^ 2) = N3.frac (27102931775615436525625) (4138757217297380448079929) := hBridge9.trans hBridge8
  have hInt11 : (70894060785650923361008794638395516090656154505164800747034775313113482089 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4138757217297380448079929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (293413305740131956665731640155377101255470914246600733912470350210549112248951756447468643381891681 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (19908971074812959210020622897945753991884895513444856684599853515625 : Int) * (27102931775615436525625 : Int) * (293413305740131956665731640155377101255470914246600733912470350210549112248951756447468643381891681 : Int) = (539591484763356762342098348308966494933900280540386160487073176081974461775415191650390625 : Int) * 70894060785650923361008794638395516090656154505164800747034775313113482089 * 4138757217297380448079929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082F04LogP3 * (q11EdgeS005G016082F04LogY ^ 2)) = N3.frac (539591484763356762342098348308966494933900280540386160487073176081974461775415191650390625) (293413305740131956665731640155377101255470914246600733912470350210549112248951756447468643381891681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (293413305740131956665731640155377101255470914246600733912470350210549112248951756447468643381891681 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (293413305740131956665731640155377101255470914246600733912470350210549112248951756447468643381891681 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (539591484763356762342098348308966494933900280540386160487073176081974461775415191650390625 : Int) * 293413305740131956665731640155377101255470914246600733912470350210549112248951756447468643381891681 = (539591484763356762342098348308966494933900280540386160487073176081974461775415191650390625 : Int) * 293413305740131956665731640155377101255470914246600733912470350210549112248951756447468643381891681 := by decide +kernel
  have hBridge19 : (q11EdgeS005G016082F04LogP3 * (q11EdgeS005G016082F04LogY ^ 2)) = q11EdgeS005G016082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082F04LogY ^ 2) 3 q11EdgeS005G016082F04LogP3 q11EdgeS005G016082F04LogP4 q11EdgeS005G016082F04LogP3_exact hBridge19
theorem q11EdgeS005G016082F04LogP5_exact : (q11EdgeS005G016082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G016082F04LogP5 := by
  have hBridge1 : q11EdgeS005G016082F04LogP5 = N3.frac (14624511198244294658382376155686275378109703871816099992521333116888313618004447524544127656065769290924072265625) (1214366436783054042516241727245188847739136103317979344453605551665263383446512014630361670033685060426960681380124308170649) := by simp only [q11EdgeS005G016082F04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082F04LogP4 = N3.frac (539591484763356762342098348308966494933900280540386160487073176081974461775415191650390625) (293413305740131956665731640155377101255470914246600733912470350210549112248951756447468643381891681) := by simp only [q11EdgeS005G016082F04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082F04LogY = N3.frac (-164629680725) (2034393574827) := by simp only [q11EdgeS005G016082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2034393574827 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2034393574827 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4138757217297380448079929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-164629680725 : Int) * (-164629680725 : Int) * (4138757217297380448079929 : Int) = (27102931775615436525625 : Int) * 2034393574827 * 2034393574827 := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082F04LogY * q11EdgeS005G016082F04LogY) = N3.frac (27102931775615436525625) (4138757217297380448079929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082F04LogY ^ 2) = (q11EdgeS005G016082F04LogY * q11EdgeS005G016082F04LogY) := pow_two q11EdgeS005G016082F04LogY
  have hBridge10 : (q11EdgeS005G016082F04LogY ^ 2) = N3.frac (27102931775615436525625) (4138757217297380448079929) := hBridge9.trans hBridge8
  have hInt11 : (293413305740131956665731640155377101255470914246600733912470350210549112248951756447468643381891681 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4138757217297380448079929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1214366436783054042516241727245188847739136103317979344453605551665263383446512014630361670033685060426960681380124308170649 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (539591484763356762342098348308966494933900280540386160487073176081974461775415191650390625 : Int) * (27102931775615436525625 : Int) * (1214366436783054042516241727245188847739136103317979344453605551665263383446512014630361670033685060426960681380124308170649 : Int) = (14624511198244294658382376155686275378109703871816099992521333116888313618004447524544127656065769290924072265625 : Int) * 293413305740131956665731640155377101255470914246600733912470350210549112248951756447468643381891681 * 4138757217297380448079929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082F04LogP4 * (q11EdgeS005G016082F04LogY ^ 2)) = N3.frac (14624511198244294658382376155686275378109703871816099992521333116888313618004447524544127656065769290924072265625) (1214366436783054042516241727245188847739136103317979344453605551665263383446512014630361670033685060426960681380124308170649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1214366436783054042516241727245188847739136103317979344453605551665263383446512014630361670033685060426960681380124308170649 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1214366436783054042516241727245188847739136103317979344453605551665263383446512014630361670033685060426960681380124308170649 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (14624511198244294658382376155686275378109703871816099992521333116888313618004447524544127656065769290924072265625 : Int) * 1214366436783054042516241727245188847739136103317979344453605551665263383446512014630361670033685060426960681380124308170649 = (14624511198244294658382376155686275378109703871816099992521333116888313618004447524544127656065769290924072265625 : Int) * 1214366436783054042516241727245188847739136103317979344453605551665263383446512014630361670033685060426960681380124308170649 := by decide +kernel
  have hBridge19 : (q11EdgeS005G016082F04LogP4 * (q11EdgeS005G016082F04LogY ^ 2)) = q11EdgeS005G016082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082F04LogY ^ 2) 4 q11EdgeS005G016082F04LogP4 q11EdgeS005G016082F04LogP5 q11EdgeS005G016082F04LogP4_exact hBridge19
theorem q11EdgeS005G016082F04LogP6_exact : (q11EdgeS005G016082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G016082F04LogP6 := by
  have hBridge1 : q11EdgeS005G016082F04LogP6 = N3.frac (396367129257739076269945847114485495740757037909485922774851812637406982020728948648517160469544279841450849329303183615207672119140625) (5025967854679568016868891673249894610797012431354793438662905292136337501637425343174991313095742443601200237722026052700478781685342615898523803921) := by simp only [q11EdgeS005G016082F04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082F04LogP5 = N3.frac (14624511198244294658382376155686275378109703871816099992521333116888313618004447524544127656065769290924072265625) (1214366436783054042516241727245188847739136103317979344453605551665263383446512014630361670033685060426960681380124308170649) := by simp only [q11EdgeS005G016082F04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082F04LogY = N3.frac (-164629680725) (2034393574827) := by simp only [q11EdgeS005G016082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2034393574827 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2034393574827 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4138757217297380448079929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-164629680725 : Int) * (-164629680725 : Int) * (4138757217297380448079929 : Int) = (27102931775615436525625 : Int) * 2034393574827 * 2034393574827 := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082F04LogY * q11EdgeS005G016082F04LogY) = N3.frac (27102931775615436525625) (4138757217297380448079929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082F04LogY ^ 2) = (q11EdgeS005G016082F04LogY * q11EdgeS005G016082F04LogY) := pow_two q11EdgeS005G016082F04LogY
  have hBridge10 : (q11EdgeS005G016082F04LogY ^ 2) = N3.frac (27102931775615436525625) (4138757217297380448079929) := hBridge9.trans hBridge8
  have hInt11 : (1214366436783054042516241727245188847739136103317979344453605551665263383446512014630361670033685060426960681380124308170649 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4138757217297380448079929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5025967854679568016868891673249894610797012431354793438662905292136337501637425343174991313095742443601200237722026052700478781685342615898523803921 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (14624511198244294658382376155686275378109703871816099992521333116888313618004447524544127656065769290924072265625 : Int) * (27102931775615436525625 : Int) * (5025967854679568016868891673249894610797012431354793438662905292136337501637425343174991313095742443601200237722026052700478781685342615898523803921 : Int) = (396367129257739076269945847114485495740757037909485922774851812637406982020728948648517160469544279841450849329303183615207672119140625 : Int) * 1214366436783054042516241727245188847739136103317979344453605551665263383446512014630361670033685060426960681380124308170649 * 4138757217297380448079929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082F04LogP5 * (q11EdgeS005G016082F04LogY ^ 2)) = N3.frac (396367129257739076269945847114485495740757037909485922774851812637406982020728948648517160469544279841450849329303183615207672119140625) (5025967854679568016868891673249894610797012431354793438662905292136337501637425343174991313095742443601200237722026052700478781685342615898523803921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5025967854679568016868891673249894610797012431354793438662905292136337501637425343174991313095742443601200237722026052700478781685342615898523803921 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5025967854679568016868891673249894610797012431354793438662905292136337501637425343174991313095742443601200237722026052700478781685342615898523803921 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (396367129257739076269945847114485495740757037909485922774851812637406982020728948648517160469544279841450849329303183615207672119140625 : Int) * 5025967854679568016868891673249894610797012431354793438662905292136337501637425343174991313095742443601200237722026052700478781685342615898523803921 = (396367129257739076269945847114485495740757037909485922774851812637406982020728948648517160469544279841450849329303183615207672119140625 : Int) * 5025967854679568016868891673249894610797012431354793438662905292136337501637425343174991313095742443601200237722026052700478781685342615898523803921 := by decide +kernel
  have hBridge19 : (q11EdgeS005G016082F04LogP5 * (q11EdgeS005G016082F04LogY ^ 2)) = q11EdgeS005G016082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082F04LogY ^ 2) 5 q11EdgeS005G016082F04LogP5 q11EdgeS005G016082F04LogP6 q11EdgeS005G016082F04LogP5_exact hBridge19
def q11EdgeS005G016082F04LogPositive : QI := ⟨((1816137451041 : Rat) / 549755813888), ((908068725521 : Rat) / 274877906944)⟩
theorem q11EdgeS005G016082F04LogPositive_exact : logPos q11EdgeS005G016082F04LogArgument q11EdgeS005G016082F04LogK = q11EdgeS005G016082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G016082F04LogArgument q11EdgeS005G016082F04LogK q11EdgeS005G016082F04LogDown q11EdgeS005G016082F04LogUp q11EdgeS005G016082F04LogY q11EdgeS005G016082F04LogH0 q11EdgeS005G016082F04LogP6 q11EdgeS005G016082F04LogPositive
    q11EdgeS005G016082F04LogDown_exact q11EdgeS005G016082F04LogUp_exact q11EdgeS005G016082F04LogY_exact q11EdgeS005G016082F04LogH0_exact q11EdgeS005G016082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082F04LogDown = N3.frac (934881947051) (1099511627776) := by simp only [q11EdgeS005G016082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G016082F04LogUp = N3.frac (233720486763) (274877906944) := by simp only [q11EdgeS005G016082F04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G016082F04LogY = N3.frac (-164629680725) (2034393574827) := by simp only [q11EdgeS005G016082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G016082F04LogH0 = N3.frac (31237043992028389946382936455684506085521148404822479181864700516961449033474967010112894538802760622947429608176115300388116) (31168738544098387091250204332626513758637826651828136507642542492741760175127141708845949530864583217625324155423190576379991) := by simp only [q11EdgeS005G016082F04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G016082F04LogP6 = N3.frac (396367129257739076269945847114485495740757037909485922774851812637406982020728948648517160469544279841450849329303183615207672119140625) (5025967854679568016868891673249894610797012431354793438662905292136337501637425343174991313095742443601200237722026052700478781685342615898523803921) := by simp only [q11EdgeS005G016082F04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (934881947051 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G016082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2034393574827 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-164629680725 : Int) * 1 < (0 : Int) * 2034393574827 := by decide +kernel
  have hBridge16 : q11EdgeS005G016082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G016082F04LogY) = N3.frac (164629680725) (2034393574827) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-164629680725) (2034393574827))
  have hInt18 : (2034393574827 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (31168738544098387091250204332626513758637826651828136507642542492741760175127141708845949530864583217625324155423190576379991 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (63409481429576421098173333444946257115677508412198578904604659228076161183225207390293724874734823024150213322436059235699788479244086557 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-164629680725 : Int) * (31237043992028389946382936455684506085521148404822479181864700516961449033474967010112894538802760622947429608176115300388116 : Int) * (63409481429576421098173333444946257115677508412198578904604659228076161183225207390293724874734823024150213322436059235699788479244086557 : Int) = (-5142544579200413282008822697287303348188666207121267798013344856255105801514343656154793674128694605104437444853445711473683005664264100 : Int) * 2034393574827 * 31168738544098387091250204332626513758637826651828136507642542492741760175127141708845949530864583217625324155423190576379991 := by decide +kernel
  have hBridge22 : (q11EdgeS005G016082F04LogY * q11EdgeS005G016082F04LogH0) = N3.frac (-5142544579200413282008822697287303348188666207121267798013344856255105801514343656154793674128694605104437444853445711473683005664264100) (63409481429576421098173333444946257115677508412198578904604659228076161183225207390293724874734823024150213322436059235699788479244086557) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (63409481429576421098173333444946257115677508412198578904604659228076161183225207390293724874734823024150213322436059235699788479244086557 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (63409481429576421098173333444946257115677508412198578904604659228076161183225207390293724874734823024150213322436059235699788479244086557 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-5142544579200413282008822697287303348188666207121267798013344856255105801514343656154793674128694605104437444853445711473683005664264100 : Int) * (63409481429576421098173333444946257115677508412198578904604659228076161183225207390293724874734823024150213322436059235699788479244086557 : Int) = (-10285089158400826564017645394574606696377332414242535596026689712510211603028687312309587348257389210208874889706891422947366011328528200 : Int) * 1 * 63409481429576421098173333444946257115677508412198578904604659228076161183225207390293724874734823024150213322436059235699788479244086557 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G016082F04LogY * q11EdgeS005G016082F04LogH0)) = N3.frac (-10285089158400826564017645394574606696377332414242535596026689712510211603028687312309587348257389210208874889706891422947366011328528200) (63409481429576421098173333444946257115677508412198578904604659228076161183225207390293724874734823024150213322436059235699788479244086557) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2034393574827 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (5025967854679568016868891673249894610797012431354793438662905292136337501637425343174991313095742443601200237722026052700478781685342615898523803921 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (10224796710847154418433999570512266706160335951875437166443591852266980421823143709914097843673518289951518183167154796470554925767305860226085406130997589496667 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (164629680725 : Int) * (396367129257739076269945847114485495740757037909485922774851812637406982020728948648517160469544279841450849329303183615207672119140625 : Int) * (10224796710847154418433999570512266706160335951875437166443591852266980421823143709914097843673518289951518183167154796470554925767305860226085406130997589496667 : Int) = (65253793939586390361677608723497409686444178520835388915305859973683831641958422147770300372784665876548106945863263505297690315544605255126953125 : Int) * 2034393574827 * 5025967854679568016868891673249894610797012431354793438662905292136337501637425343174991313095742443601200237722026052700478781685342615898523803921 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G016082F04LogY) * q11EdgeS005G016082F04LogP6) = N3.frac (65253793939586390361677608723497409686444178520835388915305859973683831641958422147770300372784665876548106945863263505297690315544605255126953125) (10224796710847154418433999570512266706160335951875437166443591852266980421823143709914097843673518289951518183167154796470554925767305860226085406130997589496667) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2034393574827 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2034393574827 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4138757217297380448079929 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-164629680725 : Int) * (-164629680725 : Int) * (4138757217297380448079929 : Int) = (27102931775615436525625 : Int) * 2034393574827 * 2034393574827 := by decide +kernel
  have hBridge37 : (q11EdgeS005G016082F04LogY * q11EdgeS005G016082F04LogY) = N3.frac (27102931775615436525625) (4138757217297380448079929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G016082F04LogY ^ 2) = (q11EdgeS005G016082F04LogY * q11EdgeS005G016082F04LogY) := pow_two q11EdgeS005G016082F04LogY
  have hBridge39 : (q11EdgeS005G016082F04LogY ^ 2) = N3.frac (27102931775615436525625) (4138757217297380448079929) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4138757217297380448079929 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4138757217297380448079929 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4138757217297380448079929 - (27102931775615436525625 : Int) * 1) * (4138757217297380448079929 : Int) = (4111654285521765011554304 : Int) * 1 * 4138757217297380448079929 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G016082F04LogY ^ 2)) = N3.frac (4111654285521765011554304) (4138757217297380448079929) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (10224796710847154418433999570512266706160335951875437166443591852266980421823143709914097843673518289951518183167154796470554925767305860226085406130997589496667 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4138757217297380448079929 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (10157838937505090896910032145673352971023302258495232212107282195792657642439674734948480380043956181911567968354627672326907160272807707538535573725856023969792 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4111654285521765011554304 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (65253793939586390361677608723497409686444178520835388915305859973683831641958422147770300372784665876548106945863263505297690315544605255126953125 : Int) * 4138757217297380448079929 * (10157838937505090896910032145673352971023302258495232212107282195792657642439674734948480380043956181911567968354627672326907160272807707538535573725856023969792 : Int) = (65253793939586390361677608723497409686444178520835388915305859973683831641958422147770300372784665876548106945863263505297690315544605255126953125 : Int) * 10224796710847154418433999570512266706160335951875437166443591852266980421823143709914097843673518289951518183167154796470554925767305860226085406130997589496667 * (4111654285521765011554304 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G016082F04LogY) * q11EdgeS005G016082F04LogP6) / ((1 : Rat) - (q11EdgeS005G016082F04LogY ^ 2))) = N3.frac (65253793939586390361677608723497409686444178520835388915305859973683831641958422147770300372784665876548106945863263505297690315544605255126953125) (10157838937505090896910032145673352971023302258495232212107282195792657642439674734948480380043956181911567968354627672326907160272807707538535573725856023969792) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (10157838937505090896910032145673352971023302258495232212107282195792657642439674734948480380043956181911567968354627672326907160272807707538535573725856023969792 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (5078919468752545448455016072836676485511651129247616106053641097896328821219837367474240190021978090955783984177313836163453580136403853769267786862928011984896 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (65253793939586390361677608723497409686444178520835388915305859973683831641958422147770300372784665876548106945863263505297690315544605255126953125 : Int) * (5078919468752545448455016072836676485511651129247616106053641097896328821219837367474240190021978090955783984177313836163453580136403853769267786862928011984896 : Int) = (65253793939586390361677608723497409686444178520835388915305859973683831641958422147770300372784665876548106945863263505297690315544605255126953125 : Int) * 1 * 10157838937505090896910032145673352971023302258495232212107282195792657642439674734948480380043956181911567968354627672326907160272807707538535573725856023969792 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G016082F04LogY) * q11EdgeS005G016082F04LogP6) / ((1 : Rat) - (q11EdgeS005G016082F04LogY ^ 2)))) = N3.frac (65253793939586390361677608723497409686444178520835388915305859973683831641958422147770300372784665876548106945863263505297690315544605255126953125) (5078919468752545448455016072836676485511651129247616106053641097896328821219837367474240190021978090955783984177313836163453580136403853769267786862928011984896) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS005G016082F04LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS005G016082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G016082F04LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G016082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((233720486763 : Int) * 1099511627776 - (934881947051 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G016082F04LogUp - q11EdgeS005G016082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (934881947051 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (934881947051 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (934881947051 : Int) = (1 : Int) * 1099511627776 * (934881947051 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G016082F04LogUp - q11EdgeS005G016082F04LogDown) / q11EdgeS005G016082F04LogDown) = N3.frac (1) (934881947051) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (63409481429576421098173333444946257115677508412198578904604659228076161183225207390293724874734823024150213322436059235699788479244086557 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (5078919468752545448455016072836676485511651129247616106053641097896328821219837367474240190021978090955783984177313836163453580136403853769267786862928011984896 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (391076799093945999531036237608424089384397136952066440166130364538017319233927477295516494631692313003595366781653165384585925670503096740233619588445456922836992 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-10285089158400826564017645394574606696377332414242535596026689712510211603028687312309587348257389210208874889706891422947366011328528200 : Int) * 5078919468752545448455016072836676485511651129247616106053641097896328821219837367474240190021978090955783984177313836163453580136403853769267786862928011984896 - (65253793939586390361677608723497409686444178520835388915305859973683831641958422147770300372784665876548106945863263505297690315544605255126953125 : Int) * 63409481429576421098173333444946257115677508412198578904604659228076161183225207390293724874734823024150213322436059235699788479244086557) * (391076799093945999531036237608424089384397136952066440166130364538017319233927477295516494631692313003595366781653165384585925670503096740233619588445456922836992 : Int) = (-63433096372673327471715897018540601320749372371455843916993336933868100664734588817015479400913779411927980223587426155873498921604400430505211050250032818449825 : Int) * 63409481429576421098173333444946257115677508412198578904604659228076161183225207390293724874734823024150213322436059235699788479244086557 * 5078919468752545448455016072836676485511651129247616106053641097896328821219837367474240190021978090955783984177313836163453580136403853769267786862928011984896 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G016082F04LogY * q11EdgeS005G016082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G016082F04LogY) * q11EdgeS005G016082F04LogP6) / ((1 : Rat) - (q11EdgeS005G016082F04LogY ^ 2))))) = N3.frac (-63433096372673327471715897018540601320749372371455843916993336933868100664734588817015479400913779411927980223587426155873498921604400430505211050250032818449825) (391076799093945999531036237608424089384397136952066440166130364538017319233927477295516494631692313003595366781653165384585925670503096740233619588445456922836992) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G016082F04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (391076799093945999531036237608424089384397136952066440166130364538017319233927477295516494631692313003595366781653165384585925670503096740233619588445456922836992 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (37295989903826332047561286698191079081001008696753162399876629308511478351013896684219026053590041447028671911397282160242645804453191446326600989193483059200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-63433096372673327471715897018540601320749372371455843916993336933868100664734588817015479400913779411927980223587426155873498921604400430505211050250032818449825 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 391076799093945999531036237608424089384397136952066440166130364538017319233927477295516494631692313003595366781653165384585925670503096740233619588445456922836992) * (37295989903826332047561286698191079081001008696753162399876629308511478351013896684219026053590041447028671911397282160242645804453191446326600989193483059200000000000000000000 : Int) = (123208599758072938169167255941045953988552806768517589231980845185036979360584633601496017310922687262107865314574099721548574081386275554968024941988239612342804517349464501807 : Int) * 391076799093945999531036237608424089384397136952066440166130364538017319233927477295516494631692313003595366781653165384585925670503096740233619588445456922836992 * 200000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G016082F04LogY * q11EdgeS005G016082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G016082F04LogY) * q11EdgeS005G016082F04LogP6) / ((1 : Rat) - (q11EdgeS005G016082F04LogY ^ 2))))) + ((q11EdgeS005G016082F04LogK : Rat) * L2.lo)) = N3.frac (123208599758072938169167255941045953988552806768517589231980845185036979360584633601496017310922687262107865314574099721548574081386275554968024941988239612342804517349464501807) (37295989903826332047561286698191079081001008696753162399876629308511478351013896684219026053590041447028671911397282160242645804453191446326600989193483059200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (63409481429576421098173333444946257115677508412198578904604659228076161183225207390293724874734823024150213322436059235699788479244086557 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (5078919468752545448455016072836676485511651129247616106053641097896328821219837367474240190021978090955783984177313836163453580136403853769267786862928011984896 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (391076799093945999531036237608424089384397136952066440166130364538017319233927477295516494631692313003595366781653165384585925670503096740233619588445456922836992 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-10285089158400826564017645394574606696377332414242535596026689712510211603028687312309587348257389210208874889706891422947366011328528200 : Int) * 5078919468752545448455016072836676485511651129247616106053641097896328821219837367474240190021978090955783984177313836163453580136403853769267786862928011984896 + (65253793939586390361677608723497409686444178520835388915305859973683831641958422147770300372784665876548106945863263505297690315544605255126953125 : Int) * 63409481429576421098173333444946257115677508412198578904604659228076161183225207390293724874734823024150213322436059235699788479244086557) * (391076799093945999531036237608424089384397136952066440166130364538017319233927477295516494631692313003595366781653165384585925670503096740233619588445456922836992 : Int) = (-63433096372663278387449200714424902969005953770364131513501128283975143562298641506942617803903022785670571385042437747403835979024584586196617181040743267668575 : Int) * 63409481429576421098173333444946257115677508412198578904604659228076161183225207390293724874734823024150213322436059235699788479244086557 * 5078919468752545448455016072836676485511651129247616106053641097896328821219837367474240190021978090955783984177313836163453580136403853769267786862928011984896 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G016082F04LogY * q11EdgeS005G016082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G016082F04LogY) * q11EdgeS005G016082F04LogP6) / ((1 : Rat) - (q11EdgeS005G016082F04LogY ^ 2))))) = N3.frac (-63433096372663278387449200714424902969005953770364131513501128283975143562298641506942617803903022785670571385042437747403835979024584586196617181040743267668575) (391076799093945999531036237608424089384397136952066440166130364538017319233927477295516494631692313003595366781653165384585925670503096740233619588445456922836992) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (391076799093945999531036237608424089384397136952066440166130364538017319233927477295516494631692313003595366781653165384585925670503096740233619588445456922836992 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (934881947051 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (391076799093945999531036237608424089384397136952066440166130364538017319233927477295516494631692313003595366781653165384585925670503096740233619588445456922836992 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-63433096372663278387449200714424902969005953770364131513501128283975143562298641506942617803903022785670571385042437747403835979024584586196617181040743267668575 : Int) * 934881947051 + (1 : Int) * 391076799093945999531036237608424089384397136952066440166130364538017319233927477295516494631692313003595366781653165384585925670503096740233619588445456922836992) * (391076799093945999531036237608424089384397136952066440166130364538017319233927477295516494631692313003595366781653165384585925670503096740233619588445456922836992 : Int) = (-63433096372244961614590807028793857020868460485311548313480917927977008498960946709201802040123240555391903463284629643348100103233046388908981837838887411225183 : Int) * 391076799093945999531036237608424089384397136952066440166130364538017319233927477295516494631692313003595366781653165384585925670503096740233619588445456922836992 * 934881947051 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G016082F04LogY * q11EdgeS005G016082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G016082F04LogY) * q11EdgeS005G016082F04LogP6) / ((1 : Rat) - (q11EdgeS005G016082F04LogY ^ 2))))) + ((q11EdgeS005G016082F04LogUp - q11EdgeS005G016082F04LogDown) / q11EdgeS005G016082F04LogDown)) = N3.frac (-63433096372244961614590807028793857020868460485311548313480917927977008498960946709201802040123240555391903463284629643348100103233046388908981837838887411225183) (391076799093945999531036237608424089384397136952066440166130364538017319233927477295516494631692313003595366781653165384585925670503096740233619588445456922836992) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G016082F04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (391076799093945999531036237608424089384397136952066440166130364538017319233927477295516494631692313003595366781653165384585925670503096740233619588445456922836992 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (37295989903826332047561286698191079081001008696753162399876629308511478351013896684219026053590041447028671911397282160242645804453191446326600989193483059200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-63433096372244961614590807028793857020868460485311548313480917927977008498960946709201802040123240555391903463284629643348100103233046388908981837838887411225183 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 391076799093945999531036237608424089384397136952066440166130364538017319233927477295516494631692313003595366781653165384585925670503096740233619588445456922836992) * (37295989903826332047561286698191079081001008696753162399876629308511478351013896684219026053590041447028671911397282160242645804453191446326600989193483059200000000000000000000 : Int) = (123208599758113790320950290645751809767965657441638699771458613576708295923867056042072929614557347624638922599259354588868003064338357222726886373182894162029790496233420198353 : Int) * 391076799093945999531036237608424089384397136952066440166130364538017319233927477295516494631692313003595366781653165384585925670503096740233619588445456922836992 * 100000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G016082F04LogY * q11EdgeS005G016082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G016082F04LogY) * q11EdgeS005G016082F04LogP6) / ((1 : Rat) - (q11EdgeS005G016082F04LogY ^ 2))))) + ((q11EdgeS005G016082F04LogUp - q11EdgeS005G016082F04LogDown) / q11EdgeS005G016082F04LogDown)) + ((q11EdgeS005G016082F04LogK : Rat) * L2.hi)) = N3.frac (123208599758113790320950290645751809767965657441638699771458613576708295923867056042072929614557347624638922599259354588868003064338357222726886373182894162029790496233420198353) (37295989903826332047561286698191079081001008696753162399876629308511478351013896684219026053590041447028671911397282160242645804453191446326600989193483059200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (37295989903826332047561286698191079081001008696753162399876629308511478351013896684219026053590041447028671911397282160242645804453191446326600989193483059200000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (3632274902082 : Int) * 37295989903826332047561286698191079081001008696753162399876629308511478351013896684219026053590041447028671911397282160242645804453191446326600989193483059200000000000000000000 ≤ (123208599758072938169167255941045953988552806768517589231980845185036979360584633601496017310922687262107865314574099721548574081386275554968024941988239612342804517349464501807 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (123208599758072938169167255941045953988552806768517589231980845185036979360584633601496017310922687262107865314574099721548574081386275554968024941988239612342804517349464501807 : Int) * 1099511627776 < ((3632274902082 : Int)+1) * 37295989903826332047561286698191079081001008696753162399876629308511478351013896684219026053590041447028671911397282160242645804453191446326600989193483059200000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G016082F04LogY * q11EdgeS005G016082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G016082F04LogY) * q11EdgeS005G016082F04LogP6) / ((1 : Rat) - (q11EdgeS005G016082F04LogY ^ 2))))) + ((q11EdgeS005G016082F04LogK : Rat) * L2.lo))) = N3.frac (3632274902082) 1099511627776 := root129_rdn_cert (3632274902082 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (37295989903826332047561286698191079081001008696753162399876629308511478351013896684219026053590041447028671911397282160242645804453191446326600989193483059200000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((3632274902084 : Int)-1) * 37295989903826332047561286698191079081001008696753162399876629308511478351013896684219026053590041447028671911397282160242645804453191446326600989193483059200000000000000000000 < (123208599758113790320950290645751809767965657441638699771458613576708295923867056042072929614557347624638922599259354588868003064338357222726886373182894162029790496233420198353 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (123208599758113790320950290645751809767965657441638699771458613576708295923867056042072929614557347624638922599259354588868003064338357222726886373182894162029790496233420198353 : Int) * 1099511627776 ≤ (3632274902084 : Int) * 37295989903826332047561286698191079081001008696753162399876629308511478351013896684219026053590041447028671911397282160242645804453191446326600989193483059200000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G016082F04LogY * q11EdgeS005G016082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G016082F04LogY) * q11EdgeS005G016082F04LogP6) / ((1 : Rat) - (q11EdgeS005G016082F04LogY ^ 2))))) + ((q11EdgeS005G016082F04LogUp - q11EdgeS005G016082F04LogDown) / q11EdgeS005G016082F04LogDown)) + ((q11EdgeS005G016082F04LogK : Rat) * L2.hi))) = N3.frac (3632274902084) 1099511627776 := root129_rup_cert (3632274902084 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G016082F04LogPositive.lo = N3.frac (1816137451041) (549755813888) := by simp only [q11EdgeS005G016082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G016082F04LogPositive.hi = N3.frac (908068725521) (274877906944) := by simp only [q11EdgeS005G016082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (3632274902082 : Int) * 549755813888 = (1816137451041 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G016082F04LogY * q11EdgeS005G016082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G016082F04LogY) * q11EdgeS005G016082F04LogP6) / ((1 : Rat) - (q11EdgeS005G016082F04LogY ^ 2))))) + ((q11EdgeS005G016082F04LogK : Rat) * L2.lo))) = q11EdgeS005G016082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (3632274902084 : Int) * 274877906944 = (908068725521 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G016082F04LogY * q11EdgeS005G016082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G016082F04LogY) * q11EdgeS005G016082F04LogP6) / ((1 : Rat) - (q11EdgeS005G016082F04LogY ^ 2))))) + ((q11EdgeS005G016082F04LogUp - q11EdgeS005G016082F04LogDown) / q11EdgeS005G016082F04LogDown)) + ((q11EdgeS005G016082F04LogK : Rat) * L2.hi))) = q11EdgeS005G016082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G016082F04LogValue : QI := ⟨((1816137451041 : Rat) / 549755813888), ((908068725521 : Rat) / 274877906944)⟩
theorem q11EdgeS005G016082F04LogValue_exact : logI q11EdgeS005G016082F04LogArgument = q11EdgeS005G016082F04LogValue := by
  refine q11LogI082_exact q11EdgeS005G016082F04LogArgument q11EdgeS005G016082F04LogK q11EdgeS005G016082F04LogPositive q11EdgeS005G016082F04LogValue q11EdgeS005G016082F04LogK_exact q11EdgeS005G016082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082F04LogArgument = N3.frac (769175316211137396874083505073305611928441) (28269518635485465554585214488736025000000) := by simp only [q11EdgeS005G016082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (28269518635485465554585214488736025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 28269518635485465554585214488736025000000 < (769175316211137396874083505073305611928441 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G016082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G016082F04LogPositive.lo = N3.frac (1816137451041) (549755813888) := by simp only [q11EdgeS005G016082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G016082F04LogPositive.hi = N3.frac (908068725521) (274877906944) := by simp only [q11EdgeS005G016082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G016082F04LogValue.lo = N3.frac (1816137451041) (549755813888) := by simp only [q11EdgeS005G016082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G016082F04LogValue.hi = N3.frac (908068725521) (274877906944) := by simp only [q11EdgeS005G016082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1816137451041 : Int) * 549755813888 = (1816137451041 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G016082F04LogPositive.lo = q11EdgeS005G016082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (908068725521 : Int) * 274877906944 = (908068725521 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeS005G016082F04LogPositive.hi = q11EdgeS005G016082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G016082F04AtanMagnitude : Rat := ((859185439268984122229 : Rat) / 175999139655000000000)
def q11EdgeS005G016082F04AtanReduced : Rat := ((175999139655000000000 : Rat) / 859185439268984122229)
def q11EdgeS005G016082F04AtanRatio : Rat := ((-155188880648984122229 : Rat) / 3612740896730936488916)
def q11EdgeS005G016082F04AtanDown : Rat := ((-47230616215 : Rat) / 1099511627776)
def q11EdgeS005G016082F04AtanUp : Rat := ((-23615308107 : Rat) / 549755813888)
def q11EdgeS005G016082F04AtanIndex : Nat := 1
theorem q11EdgeS005G016082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G016082F04AtanArgument = q11EdgeS005G016082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS005G016082F04AtanArgument = N3.frac (859185439268984122229) (175999139655000000000) := by simp only [q11EdgeS005G016082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (175999139655000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 175999139655000000000 ≤ (859185439268984122229 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G016082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G016082F04AtanMagnitude = N3.frac (859185439268984122229) (175999139655000000000) := by simp only [q11EdgeS005G016082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (175999139655000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (175999139655000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (859185439268984122229 : Int) * 175999139655000000000 = (859185439268984122229 : Int) * 175999139655000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G016082F04AtanArgument = q11EdgeS005G016082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G016082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS005G016082F04AtanMagnitude = q11EdgeS005G016082F04AtanReduced := by
  have hBridge1 : q11EdgeS005G016082F04AtanMagnitude = N3.frac (859185439268984122229) (175999139655000000000) := by simp only [q11EdgeS005G016082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (175999139655000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 175999139655000000000 < (859185439268984122229 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G016082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (175999139655000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (859185439268984122229 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (859185439268984122229 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 175999139655000000000 * (859185439268984122229 : Int) = (175999139655000000000 : Int) * 1 * (859185439268984122229 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G016082F04AtanMagnitude) = N3.frac (175999139655000000000) (859185439268984122229) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G016082F04AtanReduced = N3.frac (175999139655000000000) (859185439268984122229) := by simp only [q11EdgeS005G016082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (859185439268984122229 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (859185439268984122229 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (175999139655000000000 : Int) * 859185439268984122229 = (175999139655000000000 : Int) * 859185439268984122229 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G016082F04AtanMagnitude) = q11EdgeS005G016082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G016082F04AtanIndex_exact : atIdx q11EdgeS005G016082F04AtanReduced = q11EdgeS005G016082F04AtanIndex := by
  have hBridge1 : q11EdgeS005G016082F04AtanReduced = N3.frac (175999139655000000000) (859185439268984122229) := by simp only [q11EdgeS005G016082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (859185439268984122229 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 859185439268984122229 ≤ (175999139655000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G016082F04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (859185439268984122229 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (175999139655000000000 : Int) * 8 < (3 : Int) * 859185439268984122229 := by decide +kernel
  have hBridge25 : q11EdgeS005G016082F04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G016082F04AtanIndex]
theorem q11EdgeS005G016082F04AtanRatio_exact : (q11EdgeS005G016082F04AtanReduced - (q11EdgeS005G016082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS005G016082F04AtanReduced * ((q11EdgeS005G016082F04AtanIndex : Rat) / 4)) = q11EdgeS005G016082F04AtanRatio := by
  have hBridge1 : q11EdgeS005G016082F04AtanReduced = N3.frac (175999139655000000000) (859185439268984122229) := by simp only [q11EdgeS005G016082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G016082F04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G016082F04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G016082F04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G016082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (859185439268984122229 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3436741757075936488916 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((175999139655000000000 : Int) * 4 - (1 : Int) * 859185439268984122229) * (3436741757075936488916 : Int) = (-155188880648984122229 : Int) * 859185439268984122229 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G016082F04AtanReduced - ((q11EdgeS005G016082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-155188880648984122229) (3436741757075936488916) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (859185439268984122229 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (859185439268984122229 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (175999139655000000000 : Int) * (1 : Int) * (859185439268984122229 : Int) = (43999784913750000000 : Int) * 859185439268984122229 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G016082F04AtanReduced * ((q11EdgeS005G016082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (43999784913750000000) (859185439268984122229) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (859185439268984122229 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (859185439268984122229 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 859185439268984122229 + (43999784913750000000 : Int) * 1) * (859185439268984122229 : Int) = (903185224182734122229 : Int) * 1 * 859185439268984122229 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G016082F04AtanReduced * ((q11EdgeS005G016082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (903185224182734122229) (859185439268984122229) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3436741757075936488916 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (859185439268984122229 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3612740896730936488916 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (903185224182734122229 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-155188880648984122229 : Int) * 859185439268984122229 * (3612740896730936488916 : Int) = (-155188880648984122229 : Int) * 3436741757075936488916 * (903185224182734122229 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G016082F04AtanReduced - ((q11EdgeS005G016082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G016082F04AtanReduced * ((q11EdgeS005G016082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-155188880648984122229) (3612740896730936488916) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G016082F04AtanRatio = N3.frac (-155188880648984122229) (3612740896730936488916) := by simp only [q11EdgeS005G016082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (3612740896730936488916 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (3612740896730936488916 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-155188880648984122229 : Int) * 3612740896730936488916 = (-155188880648984122229 : Int) * 3612740896730936488916 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G016082F04AtanReduced - ((q11EdgeS005G016082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G016082F04AtanReduced * ((q11EdgeS005G016082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G016082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G016082F04AtanDown_exact : rdn q11EdgeS005G016082F04AtanRatio = q11EdgeS005G016082F04AtanDown := by
  have hBridge1 : q11EdgeS005G016082F04AtanRatio = N3.frac (-155188880648984122229) (3612740896730936488916) := by simp only [q11EdgeS005G016082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (3612740896730936488916 : Nat) := by decide +kernel
  have hInt3 : (-47230616215 : Int) * 3612740896730936488916 ≤ (-155188880648984122229 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-155188880648984122229 : Int) * 1099511627776 < ((-47230616215 : Int)+1) * 3612740896730936488916 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G016082F04AtanRatio) = N3.frac (-47230616215) 1099511627776 := root129_rdn_cert (-47230616215 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G016082F04AtanDown = N3.frac (-47230616215) (1099511627776) := by simp only [q11EdgeS005G016082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-47230616215 : Int) * 1099511627776 = (-47230616215 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G016082F04AtanRatio) = q11EdgeS005G016082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G016082F04AtanUp_exact : rup q11EdgeS005G016082F04AtanRatio = q11EdgeS005G016082F04AtanUp := by
  have hBridge1 : q11EdgeS005G016082F04AtanRatio = N3.frac (-155188880648984122229) (3612740896730936488916) := by simp only [q11EdgeS005G016082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (3612740896730936488916 : Nat) := by decide +kernel
  have hInt3 : ((-47230616214 : Int)-1) * 3612740896730936488916 < (-155188880648984122229 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-155188880648984122229 : Int) * 1099511627776 ≤ (-47230616214 : Int) * 3612740896730936488916 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G016082F04AtanRatio) = N3.frac (-47230616214) 1099511627776 := root129_rup_cert (-47230616214 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G016082F04AtanUp = N3.frac (-23615308107) (549755813888) := by simp only [q11EdgeS005G016082F04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-47230616214 : Int) * 549755813888 = (-23615308107 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G016082F04AtanRatio) = q11EdgeS005G016082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G016082F04AtanH0 : Rat := ((1788399710757652526432791181843562972158986018530096383547816748227099402829103073837978223525102292962954902038070988152593 : Rat) / (693 * 2 ^ 400))
def q11EdgeS005G016082F04AtanH1 : Rat := ((492867451665609948877203258076532023825090801406110647052980992245547340113381332761513899647350271 : Rat) / (693 * 2 ^ 320))
def q11EdgeS005G016082F04AtanH2 : Rat := ((1222813520983967223288969476011459357799158919825569241006077418718409235893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G016082F04AtanH3 : Rat := ((144481322884568213369030314066628891184791779392799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G016082F04AtanH4 : Rat := ((13278107435788483333431911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G016082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G016082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G016082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G016082F04AtanP1 : Rat := ((2230731108048620926225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G016082F04AtanP2 : Rat := ((4976161276415828089262125009066976892750625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G016082F04AtanP3 : Rat := ((11100477757967720032601538833860783904928571813528707875447640625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G016082F04AtanP4 : Rat := ((24762181048900403446691428766999868412452497368612663412845835129923778723678437890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G016082F04AtanP5 : Rat := ((55237767568914159340233669460867009977984503769118971823644974170956928934968564926660283051803322744140625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G016082F04AtanP6 : Rat := ((123220606455136060443729875399985023725954278116392863631931901793295427503137814163418506369736119701017764122415225879150390625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G016082F04AtanH6_exact : hsum (-q11EdgeS005G016082F04AtanDown ^ 2) 6 0 = q11EdgeS005G016082F04AtanH6 := by
  have hBridge1 : q11EdgeS005G016082F04AtanDown = N3.frac (-47230616215) (1099511627776) := by simp only [q11EdgeS005G016082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-47230616215 : Int) * (-47230616215 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2230731108048620926225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G016082F04AtanDown * q11EdgeS005G016082F04AtanDown) = N3.frac (2230731108048620926225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082F04AtanDown ^ 2) = (q11EdgeS005G016082F04AtanDown * q11EdgeS005G016082F04AtanDown) := pow_two q11EdgeS005G016082F04AtanDown
  have hBridge8 : (q11EdgeS005G016082F04AtanDown ^ 2) = N3.frac (2230731108048620926225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082F04AtanDown ^ 2)) = N3.frac (-2230731108048620926225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2230731108048620926225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082F04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G016082F04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G016082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G016082F04AtanH5_exact : hsum (-q11EdgeS005G016082F04AtanDown ^ 2) 5 1 = q11EdgeS005G016082F04AtanH5 := by
  have hBridge1 : q11EdgeS005G016082F04AtanDown = N3.frac (-47230616215) (1099511627776) := by simp only [q11EdgeS005G016082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-47230616215 : Int) * (-47230616215 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2230731108048620926225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G016082F04AtanDown * q11EdgeS005G016082F04AtanDown) = N3.frac (2230731108048620926225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082F04AtanDown ^ 2) = (q11EdgeS005G016082F04AtanDown * q11EdgeS005G016082F04AtanDown) := pow_two q11EdgeS005G016082F04AtanDown
  have hBridge8 : (q11EdgeS005G016082F04AtanDown ^ 2) = N3.frac (2230731108048620926225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082F04AtanDown ^ 2)) = N3.frac (-2230731108048620926225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2230731108048620926225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082F04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G016082F04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G016082F04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G016082F04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-2230731108048620926225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G016082F04AtanDown ^ 2)) * q11EdgeS005G016082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G016082F04AtanDown ^ 2)) * q11EdgeS005G016082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G016082F04AtanDown ^ 2)) * q11EdgeS005G016082F04AtanH6)) = q11EdgeS005G016082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G016082F04AtanDown ^ 2) 5 0 q11EdgeS005G016082F04AtanH6 q11EdgeS005G016082F04AtanH5 q11EdgeS005G016082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_22e5967ed6fbc3b8 : q11EdgeS005G016082F04AtanH4 = N3.frac (13278107435788483333431911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G016082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082F04AtanH4_exact : hsum (-q11EdgeS005G016082F04AtanDown ^ 2) 4 2 = q11EdgeS005G016082F04AtanH4 := by
  have hBridge1 : q11EdgeS005G016082F04AtanDown = N3.frac (-47230616215) (1099511627776) := by simp only [q11EdgeS005G016082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-47230616215 : Int) * (-47230616215 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2230731108048620926225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G016082F04AtanDown * q11EdgeS005G016082F04AtanDown) = N3.frac (2230731108048620926225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082F04AtanDown ^ 2) = (q11EdgeS005G016082F04AtanDown * q11EdgeS005G016082F04AtanDown) := pow_two q11EdgeS005G016082F04AtanDown
  have hBridge8 : (q11EdgeS005G016082F04AtanDown ^ 2) = N3.frac (2230731108048620926225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082F04AtanDown ^ 2)) = N3.frac (-2230731108048620926225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2230731108048620926225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082F04AtanH4 = N3.frac (13278107435788483333431911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_22e5967ed6fbc3b8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G016082F04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G016082F04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2230731108048620926225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2230731108048620926225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G016082F04AtanDown ^ 2)) * q11EdgeS005G016082F04AtanH5) = N3.frac (-2230731108048620926225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2230731108048620926225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13278107435788483333431911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G016082F04AtanDown ^ 2)) * q11EdgeS005G016082F04AtanH5)) = N3.frac (13278107435788483333431911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13278107435788483333431911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13278107435788483333431911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G016082F04AtanDown ^ 2)) * q11EdgeS005G016082F04AtanH5)) = q11EdgeS005G016082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G016082F04AtanDown ^ 2) 4 1 q11EdgeS005G016082F04AtanH5 q11EdgeS005G016082F04AtanH4 q11EdgeS005G016082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4f5dd4167e81a1a0 : q11EdgeS005G016082F04AtanH3 = N3.frac (144481322884568213369030314066628891184791779392799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G016082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082F04AtanH3_exact : hsum (-q11EdgeS005G016082F04AtanDown ^ 2) 3 3 = q11EdgeS005G016082F04AtanH3 := by
  have hBridge1 : q11EdgeS005G016082F04AtanDown = N3.frac (-47230616215) (1099511627776) := by simp only [q11EdgeS005G016082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-47230616215 : Int) * (-47230616215 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2230731108048620926225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G016082F04AtanDown * q11EdgeS005G016082F04AtanDown) = N3.frac (2230731108048620926225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082F04AtanDown ^ 2) = (q11EdgeS005G016082F04AtanDown * q11EdgeS005G016082F04AtanDown) := pow_two q11EdgeS005G016082F04AtanDown
  have hBridge8 : (q11EdgeS005G016082F04AtanDown ^ 2) = N3.frac (2230731108048620926225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082F04AtanDown ^ 2)) = N3.frac (-2230731108048620926225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2230731108048620926225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082F04AtanH3 = N3.frac (144481322884568213369030314066628891184791779392799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4f5dd4167e81a1a0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G016082F04AtanH4 = N3.frac (13278107435788483333431911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_22e5967ed6fbc3b8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2230731108048620926225 : Int) * (13278107435788483333431911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-29619887313025076162069196040446823020791765975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G016082F04AtanDown ^ 2)) * q11EdgeS005G016082F04AtanH4) = N3.frac (-29619887313025076162069196040446823020791765975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-29619887313025076162069196040446823020791765975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144481322884568213369030314066628891184791779392799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G016082F04AtanDown ^ 2)) * q11EdgeS005G016082F04AtanH4)) = N3.frac (144481322884568213369030314066628891184791779392799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144481322884568213369030314066628891184791779392799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144481322884568213369030314066628891184791779392799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G016082F04AtanDown ^ 2)) * q11EdgeS005G016082F04AtanH4)) = q11EdgeS005G016082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G016082F04AtanDown ^ 2) 3 2 q11EdgeS005G016082F04AtanH4 q11EdgeS005G016082F04AtanH3 q11EdgeS005G016082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b4a308f605b38ee3 : q11EdgeS005G016082F04AtanH2 = N3.frac (1222813520983967223288969476011459357799158919825569241006077418718409235893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G016082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082F04AtanH2_exact : hsum (-q11EdgeS005G016082F04AtanDown ^ 2) 2 4 = q11EdgeS005G016082F04AtanH2 := by
  have hBridge1 : q11EdgeS005G016082F04AtanDown = N3.frac (-47230616215) (1099511627776) := by simp only [q11EdgeS005G016082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-47230616215 : Int) * (-47230616215 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2230731108048620926225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G016082F04AtanDown * q11EdgeS005G016082F04AtanDown) = N3.frac (2230731108048620926225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082F04AtanDown ^ 2) = (q11EdgeS005G016082F04AtanDown * q11EdgeS005G016082F04AtanDown) := pow_two q11EdgeS005G016082F04AtanDown
  have hBridge8 : (q11EdgeS005G016082F04AtanDown ^ 2) = N3.frac (2230731108048620926225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082F04AtanDown ^ 2)) = N3.frac (-2230731108048620926225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2230731108048620926225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082F04AtanH2 = N3.frac (1222813520983967223288969476011459357799158919825569241006077418718409235893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b4a308f605b38ee3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G016082F04AtanH3 = N3.frac (144481322884568213369030314066628891184791779392799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4f5dd4167e81a1a0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2230731108048620926225 : Int) * (144481322884568213369030314066628891184791779392799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-322298981490623422451138400676634733857484141846939394439135755475253775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G016082F04AtanDown ^ 2)) * q11EdgeS005G016082F04AtanH3) = N3.frac (-322298981490623422451138400676634733857484141846939394439135755475253775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-322298981490623422451138400676634733857484141846939394439135755475253775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222813520983967223288969476011459357799158919825569241006077418718409235893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G016082F04AtanDown ^ 2)) * q11EdgeS005G016082F04AtanH3)) = N3.frac (1222813520983967223288969476011459357799158919825569241006077418718409235893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1222813520983967223288969476011459357799158919825569241006077418718409235893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222813520983967223288969476011459357799158919825569241006077418718409235893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G016082F04AtanDown ^ 2)) * q11EdgeS005G016082F04AtanH3)) = q11EdgeS005G016082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G016082F04AtanDown ^ 2) 2 3 q11EdgeS005G016082F04AtanH3 q11EdgeS005G016082F04AtanH2 q11EdgeS005G016082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0883264980b1463e : q11EdgeS005G016082F04AtanH1 = N3.frac (492867451665609948877203258076532023825090801406110647052980992245547340113381332761513899647350271) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G016082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082F04AtanH1_exact : hsum (-q11EdgeS005G016082F04AtanDown ^ 2) 1 5 = q11EdgeS005G016082F04AtanH1 := by
  have hBridge1 : q11EdgeS005G016082F04AtanDown = N3.frac (-47230616215) (1099511627776) := by simp only [q11EdgeS005G016082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-47230616215 : Int) * (-47230616215 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2230731108048620926225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G016082F04AtanDown * q11EdgeS005G016082F04AtanDown) = N3.frac (2230731108048620926225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082F04AtanDown ^ 2) = (q11EdgeS005G016082F04AtanDown * q11EdgeS005G016082F04AtanDown) := pow_two q11EdgeS005G016082F04AtanDown
  have hBridge8 : (q11EdgeS005G016082F04AtanDown ^ 2) = N3.frac (2230731108048620926225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082F04AtanDown ^ 2)) = N3.frac (-2230731108048620926225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2230731108048620926225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082F04AtanH1 = N3.frac (492867451665609948877203258076532023825090801406110647052980992245547340113381332761513899647350271) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0883264980b1463e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G016082F04AtanH2 = N3.frac (1222813520983967223288969476011459357799158919825569241006077418718409235893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b4a308f605b38ee3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2230731108048620926225 : Int) * (1222813520983967223288969476011459357799158919825569241006077418718409235893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-545553632120280156046756048634514648133943258276142804785619161385416541946634293790342434998785 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G016082F04AtanDown ^ 2)) * q11EdgeS005G016082F04AtanH2) = N3.frac (-545553632120280156046756048634514648133943258276142804785619161385416541946634293790342434998785) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-545553632120280156046756048634514648133943258276142804785619161385416541946634293790342434998785 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (492867451665609948877203258076532023825090801406110647052980992245547340113381332761513899647350271 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G016082F04AtanDown ^ 2)) * q11EdgeS005G016082F04AtanH2)) = N3.frac (492867451665609948877203258076532023825090801406110647052980992245547340113381332761513899647350271) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (492867451665609948877203258076532023825090801406110647052980992245547340113381332761513899647350271 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (492867451665609948877203258076532023825090801406110647052980992245547340113381332761513899647350271 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G016082F04AtanDown ^ 2)) * q11EdgeS005G016082F04AtanH2)) = q11EdgeS005G016082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G016082F04AtanDown ^ 2) 1 4 q11EdgeS005G016082F04AtanH2 q11EdgeS005G016082F04AtanH1 q11EdgeS005G016082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_00473b9ecb740899 : q11EdgeS005G016082F04AtanH0 = N3.frac (1788399710757652526432791181843562972158986018530096383547816748227099402829103073837978223525102292962954902038070988152593) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G016082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082F04AtanH0_exact : hsum (-q11EdgeS005G016082F04AtanDown ^ 2) 0 6 = q11EdgeS005G016082F04AtanH0 := by
  have hBridge1 : q11EdgeS005G016082F04AtanDown = N3.frac (-47230616215) (1099511627776) := by simp only [q11EdgeS005G016082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-47230616215 : Int) * (-47230616215 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2230731108048620926225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G016082F04AtanDown * q11EdgeS005G016082F04AtanDown) = N3.frac (2230731108048620926225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082F04AtanDown ^ 2) = (q11EdgeS005G016082F04AtanDown * q11EdgeS005G016082F04AtanDown) := pow_two q11EdgeS005G016082F04AtanDown
  have hBridge8 : (q11EdgeS005G016082F04AtanDown ^ 2) = N3.frac (2230731108048620926225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082F04AtanDown ^ 2)) = N3.frac (-2230731108048620926225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2230731108048620926225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082F04AtanH0 = N3.frac (1788399710757652526432791181843562972158986018530096383547816748227099402829103073837978223525102292962954902038070988152593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_00473b9ecb740899
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G016082F04AtanH1 = N3.frac (492867451665609948877203258076532023825090801406110647052980992245547340113381332761513899647350271) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0883264980b1463e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2230731108048620926225 : Int) * (492867451665609948877203258076532023825090801406110647052980992245547340113381332761513899647350271 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-1099454756575126198760804354524256751500095900555510843830185855569399228567874040366006298033224222125996139043024756975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G016082F04AtanDown ^ 2)) * q11EdgeS005G016082F04AtanH1) = N3.frac (-1099454756575126198760804354524256751500095900555510843830185855569399228567874040366006298033224222125996139043024756975) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-1099454756575126198760804354524256751500095900555510843830185855569399228567874040366006298033224222125996139043024756975 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1788399710757652526432791181843562972158986018530096383547816748227099402829103073837978223525102292962954902038070988152593 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G016082F04AtanDown ^ 2)) * q11EdgeS005G016082F04AtanH1)) = N3.frac (1788399710757652526432791181843562972158986018530096383547816748227099402829103073837978223525102292962954902038070988152593) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1788399710757652526432791181843562972158986018530096383547816748227099402829103073837978223525102292962954902038070988152593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1788399710757652526432791181843562972158986018530096383547816748227099402829103073837978223525102292962954902038070988152593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G016082F04AtanDown ^ 2)) * q11EdgeS005G016082F04AtanH1)) = q11EdgeS005G016082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G016082F04AtanDown ^ 2) 0 5 q11EdgeS005G016082F04AtanH1 q11EdgeS005G016082F04AtanH0 q11EdgeS005G016082F04AtanH1_exact hBridge33
theorem q11EdgeS005G016082F04AtanP0_exact : (q11EdgeS005G016082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G016082F04AtanP0 := by
  have hBridge1 : q11EdgeS005G016082F04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G016082F04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G016082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_bdfda16ba64810f0 : q11EdgeS005G016082F04AtanP1 = N3.frac (2230731108048620926225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G016082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082F04AtanP1_exact : (q11EdgeS005G016082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G016082F04AtanP1 := by
  have hBridge1 : q11EdgeS005G016082F04AtanP1 = N3.frac (2230731108048620926225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bdfda16ba64810f0
  have hBridge2 : q11EdgeS005G016082F04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G016082F04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082F04AtanDown = N3.frac (-47230616215) (1099511627776) := by simp only [q11EdgeS005G016082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-47230616215 : Int) * (-47230616215 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2230731108048620926225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G016082F04AtanDown * q11EdgeS005G016082F04AtanDown) = N3.frac (2230731108048620926225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082F04AtanDown ^ 2) = (q11EdgeS005G016082F04AtanDown * q11EdgeS005G016082F04AtanDown) := pow_two q11EdgeS005G016082F04AtanDown
  have hBridge10 : (q11EdgeS005G016082F04AtanDown ^ 2) = N3.frac (2230731108048620926225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2230731108048620926225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2230731108048620926225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G016082F04AtanP0 * (q11EdgeS005G016082F04AtanDown ^ 2)) = N3.frac (2230731108048620926225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2230731108048620926225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2230731108048620926225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082F04AtanP0 * (q11EdgeS005G016082F04AtanDown ^ 2)) = q11EdgeS005G016082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082F04AtanDown ^ 2) 0 q11EdgeS005G016082F04AtanP0 q11EdgeS005G016082F04AtanP1 q11EdgeS005G016082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_88dadd3d671a93e3 : q11EdgeS005G016082F04AtanP2 = N3.frac (4976161276415828089262125009066976892750625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G016082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082F04AtanP2_exact : (q11EdgeS005G016082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G016082F04AtanP2 := by
  have hBridge1 : q11EdgeS005G016082F04AtanP2 = N3.frac (4976161276415828089262125009066976892750625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_88dadd3d671a93e3
  have hBridge2 : q11EdgeS005G016082F04AtanP1 = N3.frac (2230731108048620926225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bdfda16ba64810f0
  have hBridge3 : q11EdgeS005G016082F04AtanDown = N3.frac (-47230616215) (1099511627776) := by simp only [q11EdgeS005G016082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-47230616215 : Int) * (-47230616215 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2230731108048620926225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G016082F04AtanDown * q11EdgeS005G016082F04AtanDown) = N3.frac (2230731108048620926225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082F04AtanDown ^ 2) = (q11EdgeS005G016082F04AtanDown * q11EdgeS005G016082F04AtanDown) := pow_two q11EdgeS005G016082F04AtanDown
  have hBridge10 : (q11EdgeS005G016082F04AtanDown ^ 2) = N3.frac (2230731108048620926225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2230731108048620926225 : Int) * (2230731108048620926225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (4976161276415828089262125009066976892750625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G016082F04AtanP1 * (q11EdgeS005G016082F04AtanDown ^ 2)) = N3.frac (4976161276415828089262125009066976892750625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4976161276415828089262125009066976892750625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (4976161276415828089262125009066976892750625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082F04AtanP1 * (q11EdgeS005G016082F04AtanDown ^ 2)) = q11EdgeS005G016082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082F04AtanDown ^ 2) 1 q11EdgeS005G016082F04AtanP1 q11EdgeS005G016082F04AtanP2 q11EdgeS005G016082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f51ee049804aa57f : q11EdgeS005G016082F04AtanP3 = N3.frac (11100477757967720032601538833860783904928571813528707875447640625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G016082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082F04AtanP3_exact : (q11EdgeS005G016082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G016082F04AtanP3 := by
  have hBridge1 : q11EdgeS005G016082F04AtanP3 = N3.frac (11100477757967720032601538833860783904928571813528707875447640625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f51ee049804aa57f
  have hBridge2 : q11EdgeS005G016082F04AtanP2 = N3.frac (4976161276415828089262125009066976892750625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_88dadd3d671a93e3
  have hBridge3 : q11EdgeS005G016082F04AtanDown = N3.frac (-47230616215) (1099511627776) := by simp only [q11EdgeS005G016082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-47230616215 : Int) * (-47230616215 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2230731108048620926225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G016082F04AtanDown * q11EdgeS005G016082F04AtanDown) = N3.frac (2230731108048620926225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082F04AtanDown ^ 2) = (q11EdgeS005G016082F04AtanDown * q11EdgeS005G016082F04AtanDown) := pow_two q11EdgeS005G016082F04AtanDown
  have hBridge10 : (q11EdgeS005G016082F04AtanDown ^ 2) = N3.frac (2230731108048620926225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4976161276415828089262125009066976892750625 : Int) * (2230731108048620926225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (11100477757967720032601538833860783904928571813528707875447640625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G016082F04AtanP2 * (q11EdgeS005G016082F04AtanDown ^ 2)) = N3.frac (11100477757967720032601538833860783904928571813528707875447640625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11100477757967720032601538833860783904928571813528707875447640625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (11100477757967720032601538833860783904928571813528707875447640625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082F04AtanP2 * (q11EdgeS005G016082F04AtanDown ^ 2)) = q11EdgeS005G016082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082F04AtanDown ^ 2) 2 q11EdgeS005G016082F04AtanP2 q11EdgeS005G016082F04AtanP3 q11EdgeS005G016082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_51a39fdf6aeca76f : q11EdgeS005G016082F04AtanP4 = N3.frac (24762181048900403446691428766999868412452497368612663412845835129923778723678437890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G016082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082F04AtanP4_exact : (q11EdgeS005G016082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G016082F04AtanP4 := by
  have hBridge1 : q11EdgeS005G016082F04AtanP4 = N3.frac (24762181048900403446691428766999868412452497368612663412845835129923778723678437890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_51a39fdf6aeca76f
  have hBridge2 : q11EdgeS005G016082F04AtanP3 = N3.frac (11100477757967720032601538833860783904928571813528707875447640625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f51ee049804aa57f
  have hBridge3 : q11EdgeS005G016082F04AtanDown = N3.frac (-47230616215) (1099511627776) := by simp only [q11EdgeS005G016082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-47230616215 : Int) * (-47230616215 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2230731108048620926225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G016082F04AtanDown * q11EdgeS005G016082F04AtanDown) = N3.frac (2230731108048620926225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082F04AtanDown ^ 2) = (q11EdgeS005G016082F04AtanDown * q11EdgeS005G016082F04AtanDown) := pow_two q11EdgeS005G016082F04AtanDown
  have hBridge10 : (q11EdgeS005G016082F04AtanDown ^ 2) = N3.frac (2230731108048620926225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11100477757967720032601538833860783904928571813528707875447640625 : Int) * (2230731108048620926225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (24762181048900403446691428766999868412452497368612663412845835129923778723678437890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G016082F04AtanP3 * (q11EdgeS005G016082F04AtanDown ^ 2)) = N3.frac (24762181048900403446691428766999868412452497368612663412845835129923778723678437890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24762181048900403446691428766999868412452497368612663412845835129923778723678437890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (24762181048900403446691428766999868412452497368612663412845835129923778723678437890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082F04AtanP3 * (q11EdgeS005G016082F04AtanDown ^ 2)) = q11EdgeS005G016082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082F04AtanDown ^ 2) 3 q11EdgeS005G016082F04AtanP3 q11EdgeS005G016082F04AtanP4 q11EdgeS005G016082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0cc2aa9684a6c559 : q11EdgeS005G016082F04AtanP5 = N3.frac (55237767568914159340233669460867009977984503769118971823644974170956928934968564926660283051803322744140625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G016082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082F04AtanP5_exact : (q11EdgeS005G016082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G016082F04AtanP5 := by
  have hBridge1 : q11EdgeS005G016082F04AtanP5 = N3.frac (55237767568914159340233669460867009977984503769118971823644974170956928934968564926660283051803322744140625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0cc2aa9684a6c559
  have hBridge2 : q11EdgeS005G016082F04AtanP4 = N3.frac (24762181048900403446691428766999868412452497368612663412845835129923778723678437890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_51a39fdf6aeca76f
  have hBridge3 : q11EdgeS005G016082F04AtanDown = N3.frac (-47230616215) (1099511627776) := by simp only [q11EdgeS005G016082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-47230616215 : Int) * (-47230616215 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2230731108048620926225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G016082F04AtanDown * q11EdgeS005G016082F04AtanDown) = N3.frac (2230731108048620926225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082F04AtanDown ^ 2) = (q11EdgeS005G016082F04AtanDown * q11EdgeS005G016082F04AtanDown) := pow_two q11EdgeS005G016082F04AtanDown
  have hBridge10 : (q11EdgeS005G016082F04AtanDown ^ 2) = N3.frac (2230731108048620926225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (24762181048900403446691428766999868412452497368612663412845835129923778723678437890625 : Int) * (2230731108048620926225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (55237767568914159340233669460867009977984503769118971823644974170956928934968564926660283051803322744140625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G016082F04AtanP4 * (q11EdgeS005G016082F04AtanDown ^ 2)) = N3.frac (55237767568914159340233669460867009977984503769118971823644974170956928934968564926660283051803322744140625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (55237767568914159340233669460867009977984503769118971823644974170956928934968564926660283051803322744140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (55237767568914159340233669460867009977984503769118971823644974170956928934968564926660283051803322744140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082F04AtanP4 * (q11EdgeS005G016082F04AtanDown ^ 2)) = q11EdgeS005G016082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082F04AtanDown ^ 2) 4 q11EdgeS005G016082F04AtanP4 q11EdgeS005G016082F04AtanP5 q11EdgeS005G016082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e89097b6c117d657 : q11EdgeS005G016082F04AtanP6 = N3.frac (123220606455136060443729875399985023725954278116392863631931901793295427503137814163418506369736119701017764122415225879150390625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G016082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082F04AtanP6_exact : (q11EdgeS005G016082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G016082F04AtanP6 := by
  have hBridge1 : q11EdgeS005G016082F04AtanP6 = N3.frac (123220606455136060443729875399985023725954278116392863631931901793295427503137814163418506369736119701017764122415225879150390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e89097b6c117d657
  have hBridge2 : q11EdgeS005G016082F04AtanP5 = N3.frac (55237767568914159340233669460867009977984503769118971823644974170956928934968564926660283051803322744140625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0cc2aa9684a6c559
  have hBridge3 : q11EdgeS005G016082F04AtanDown = N3.frac (-47230616215) (1099511627776) := by simp only [q11EdgeS005G016082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-47230616215 : Int) * (-47230616215 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2230731108048620926225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G016082F04AtanDown * q11EdgeS005G016082F04AtanDown) = N3.frac (2230731108048620926225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082F04AtanDown ^ 2) = (q11EdgeS005G016082F04AtanDown * q11EdgeS005G016082F04AtanDown) := pow_two q11EdgeS005G016082F04AtanDown
  have hBridge10 : (q11EdgeS005G016082F04AtanDown ^ 2) = N3.frac (2230731108048620926225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (55237767568914159340233669460867009977984503769118971823644974170956928934968564926660283051803322744140625 : Int) * (2230731108048620926225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (123220606455136060443729875399985023725954278116392863631931901793295427503137814163418506369736119701017764122415225879150390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G016082F04AtanP5 * (q11EdgeS005G016082F04AtanDown ^ 2)) = N3.frac (123220606455136060443729875399985023725954278116392863631931901793295427503137814163418506369736119701017764122415225879150390625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (123220606455136060443729875399985023725954278116392863631931901793295427503137814163418506369736119701017764122415225879150390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (123220606455136060443729875399985023725954278116392863631931901793295427503137814163418506369736119701017764122415225879150390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082F04AtanP5 * (q11EdgeS005G016082F04AtanDown ^ 2)) = q11EdgeS005G016082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082F04AtanDown ^ 2) 5 q11EdgeS005G016082F04AtanP5 q11EdgeS005G016082F04AtanP6 q11EdgeS005G016082F04AtanP5_exact hBridge19
def q11EdgeS005G016082F04AtanSeries : QI := ⟨((-1327489847135601617936431707680429358125123608426267598026580297989633492274733494208360919725657269785692964417080317384468204612757545891859159913630607774435 : Rat) / (9009 * 2 ^ 520)), ((-1327489847107477777180412683526665668097077162646781767884684412618667270108123671970043308484123308820308642495231605817005653188911375133190786902187587235101 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS005G016082F04AtanShifted : QI := ⟨((2979210960160858883861296350716911708531614867221274477463759791632692249898735412356990526261483969569135985077178690911953201944231626785357999184355254038572763605512659649 : Rat) / (4295825958251953125 * 2 ^ 520)), ((2979210960174269376194643664728428447876363550234432370471169949785252131395090728300765784221213852924732747603007889583891627911053307716794921735192040205451215630389566783 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G016082F04AtanPositive : QI := ⟨((20182162018286227553778324963136970009053069263697494187416612376887365022789610924307840163478673498561944078394845204826337587548678787690308850243422903938033704101756445377 : Rat) / (4295825958251953125 * 2 ^ 520)), ((20182162018299638046185397217114827603665190011657451682329821855521929831007103670089560594867927664579899291575084579877706858858763440321050868454814393869955747889265073471 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G016082F04AtanValue : QI := ⟨((752476767797 : Rat) / 549755813888), ((376238383899 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_64fc27689273023c : q11EdgeS005G016082F04AtanSeries.lo = N3.frac (-1327489847135601617936431707680429358125123608426267598026580297989633492274733494208360919725657269785692964417080317384468204612757545891859159913630607774435) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G016082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cd684ee528d52588 : q11EdgeS005G016082F04AtanSeries.hi = N3.frac (-1327489847107477777180412683526665668097077162646781767884684412618667270108123671970043308484123308820308642495231605817005653188911375133190786902187587235101) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G016082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082F04AtanSeries_exact : atser q11EdgeS005G016082F04AtanRatio = q11EdgeS005G016082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G016082F04AtanRatio q11EdgeS005G016082F04AtanDown q11EdgeS005G016082F04AtanUp q11EdgeS005G016082F04AtanH0 q11EdgeS005G016082F04AtanP6 q11EdgeS005G016082F04AtanSeries
    q11EdgeS005G016082F04AtanDown_exact q11EdgeS005G016082F04AtanUp_exact q11EdgeS005G016082F04AtanH0_exact q11EdgeS005G016082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082F04AtanDown = N3.frac (-47230616215) (1099511627776) := by simp only [q11EdgeS005G016082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G016082F04AtanUp = N3.frac (-23615308107) (549755813888) := by simp only [q11EdgeS005G016082F04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G016082F04AtanH0 = N3.frac (1788399710757652526432791181843562972158986018530096383547816748227099402829103073837978223525102292962954902038070988152593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_00473b9ecb740899
  have hBridge7 : q11EdgeS005G016082F04AtanP6 = N3.frac (123220606455136060443729875399985023725954278116392863631931901793295427503137814163418506369736119701017764122415225879150390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e89097b6c117d657
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-47230616215 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G016082F04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-47230616215 : Int) * (1788399710757652526432791181843562972158986018530096383547816748227099402829103073837978223525102292962954902038070988152593 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (-84467220377811693350272303300889598906225798604745860718306372936663413557677052513118356566841590817549818190513052160360931840095495 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G016082F04AtanDown * q11EdgeS005G016082F04AtanH0) = N3.frac (-84467220377811693350272303300889598906225798604745860718306372936663413557677052513118356566841590817549818190513052160360931840095495) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G016082F04AtanDown) = N3.frac (47230616215) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-47230616215) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (47230616215 : Int) * (123220606455136060443729875399985023725954278116392863631931901793295427503137814163418506369736119701017764122415225879150390625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (5819785173262082886424848348146462272348215844352724442364606672614206596515057809006410766777539560422070562163189812370688069876708984375 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G016082F04AtanDown) * q11EdgeS005G016082F04AtanP6) = N3.frac (5819785173262082886424848348146462272348215844352724442364606672614206596515057809006410766777539560422070562163189812370688069876708984375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (5819785173262082886424848348146462272348215844352724442364606672614206596515057809006410766777539560422070562163189812370688069876708984375 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (5819785173262082886424848348146462272348215844352724442364606672614206596515057809006410766777539560422070562163189812370688069876708984375 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G016082F04AtanDown) * q11EdgeS005G016082F04AtanP6) / (13 : Rat)) = N3.frac (5819785173262082886424848348146462272348215844352724442364606672614206596515057809006410766777539560422070562163189812370688069876708984375) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt33 : ((-84467220377811693350272303300889598906225798604745860718306372936663413557677052513118356566841590817549818190513052160360931840095495 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (5819785173262082886424848348146462272348215844352724442364606672614206596515057809006410766777539560422070562163189812370688069876708984375 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-1327489847135601617936431707680429358125123608426267598026580297989633492274733494208360919725657269785692964417080317384468204612757545891859159913630607774435 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G016082F04AtanDown * q11EdgeS005G016082F04AtanH0) - (((-q11EdgeS005G016082F04AtanDown) * q11EdgeS005G016082F04AtanP6) / (13 : Rat))) = N3.frac (-1327489847135601617936431707680429358125123608426267598026580297989633492274733494208360919725657269785692964417080317384468204612757545891859159913630607774435) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt38 : ((-84467220377811693350272303300889598906225798604745860718306372936663413557677052513118356566841590817549818190513052160360931840095495 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (5819785173262082886424848348146462272348215844352724442364606672614206596515057809006410766777539560422070562163189812370688069876708984375 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-1327489847135601609870209457539182477540283797895270888551953137716757415157388645965070576955787146502807641663410486639478405454576465946085495064511955430685 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G016082F04AtanDown * q11EdgeS005G016082F04AtanH0) + (((-q11EdgeS005G016082F04AtanDown) * q11EdgeS005G016082F04AtanP6) / (13 : Rat))) = N3.frac (-1327489847135601609870209457539182477540283797895270888551953137716757415157388645965070576955787146502807641663410486639478405454576465946085495064511955430685) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-23615308107 : Int) * 1099511627776 - (-47230616215 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G016082F04AtanUp - q11EdgeS005G016082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt48 : ((-1327489847135601609870209457539182477540283797895270888551953137716757415157388645965070576955787146502807641663410486639478405454576465946085495064511955430685 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-1327489847107477777180412683526665668097077162646781767884684412618667270108123671970043308484123308820308642495231605817005653188911375133190786902187587235101 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G016082F04AtanDown * q11EdgeS005G016082F04AtanH0) + (((-q11EdgeS005G016082F04AtanDown) * q11EdgeS005G016082F04AtanP6) / (13 : Rat))) + (q11EdgeS005G016082F04AtanUp - q11EdgeS005G016082F04AtanDown)) = N3.frac (-1327489847107477777180412683526665668097077162646781767884684412618667270108123671970043308484123308820308642495231605817005653188911375133190786902187587235101) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G016082F04AtanSeries.lo = N3.frac (-1327489847135601617936431707680429358125123608426267598026580297989633492274733494208360919725657269785692964417080317384468204612757545891859159913630607774435) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_64fc27689273023c
  have hBridge53 : q11EdgeS005G016082F04AtanSeries.hi = N3.frac (-1327489847107477777180412683526665668097077162646781767884684412618667270108123671970043308484123308820308642495231605817005653188911375133190786902187587235101) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cd684ee528d52588
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt56 : (-1327489847135601617936431707680429358125123608426267598026580297989633492274733494208360919725657269785692964417080317384468204612757545891859159913630607774435 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (-1327489847135601617936431707680429358125123608426267598026580297989633492274733494208360919725657269785692964417080317384468204612757545891859159913630607774435 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G016082F04AtanDown * q11EdgeS005G016082F04AtanH0) - (((-q11EdgeS005G016082F04AtanDown) * q11EdgeS005G016082F04AtanP6) / (13 : Rat))) = q11EdgeS005G016082F04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt60 : (-1327489847107477777180412683526665668097077162646781767884684412618667270108123671970043308484123308820308642495231605817005653188911375133190786902187587235101 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (-1327489847107477777180412683526665668097077162646781767884684412618667270108123671970043308484123308820308642495231605817005653188911375133190786902187587235101 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G016082F04AtanDown * q11EdgeS005G016082F04AtanH0) + (((-q11EdgeS005G016082F04AtanDown) * q11EdgeS005G016082F04AtanP6) / (13 : Rat))) + (q11EdgeS005G016082F04AtanUp - q11EdgeS005G016082F04AtanDown)) = q11EdgeS005G016082F04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_7067938b264f5484 : q11EdgeS005G016082F04AtanShifted.lo = N3.frac (2979210960160858883861296350716911708531614867221274477463759791632692249898735412356990526261483969569135985077178690911953201944231626785357999184355254038572763605512659649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G016082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3bef06416f1d6f0c : q11EdgeS005G016082F04AtanShifted.hi = N3.frac (2979210960174269376194643664728428447876363550234432370471169949785252131395090728300765784221213852924732747603007889583891627911053307716794921735192040205451215630389566783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G016082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082F04AtanShifted_exact : atanS q11EdgeS005G016082F04AtanReduced = q11EdgeS005G016082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G016082F04AtanReduced q11EdgeS005G016082F04AtanRatio q11EdgeS005G016082F04AtanIndex q11EdgeS005G016082F04AtanSeries q11EdgeS005G016082F04AtanShifted
    q11EdgeS005G016082F04AtanIndex_exact q11EdgeS005G016082F04AtanRatio_exact q11EdgeS005G016082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G016082F04AtanSeries.lo = N3.frac (-1327489847135601617936431707680429358125123608426267598026580297989633492274733494208360919725657269785692964417080317384468204612757545891859159913630607774435) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_64fc27689273023c
  have hBridge9 : q11EdgeS005G016082F04AtanSeries.hi = N3.frac (-1327489847107477777180412683526665668097077162646781767884684412618667270108123671970043308484123308820308642495231605817005653188911375133190786902187587235101) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cd684ee528d52588
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (-1327489847135601617936431707680429358125123608426267598026580297989633492274733494208360919725657269785692964417080317384468204612757545891859159913630607774435 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2979210960160858883861296350716911708531614867221274477463759791632692249898735412356990526261483969569135985077178690911953201944231626785357999184355254038572763605512659649 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G016082F04AtanSeries.lo) = N3.frac (2979210960160858883861296350716911708531614867221274477463759791632692249898735412356990526261483969569135985077178690911953201944231626785357999184355254038572763605512659649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (-1327489847107477777180412683526665668097077162646781767884684412618667270108123671970043308484123308820308642495231605817005653188911375133190786902187587235101 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2979210960174269376194643664728428447876363550234432370471169949785252131395090728300765784221213852924732747603007889583891627911053307716794921735192040205451215630389566783 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G016082F04AtanSeries.hi) = N3.frac (2979210960174269376194643664728428447876363550234432370471169949785252131395090728300765784221213852924732747603007889583891627911053307716794921735192040205451215630389566783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G016082F04AtanShifted.lo = N3.frac (2979210960160858883861296350716911708531614867221274477463759791632692249898735412356990526261483969569135985077178690911953201944231626785357999184355254038572763605512659649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7067938b264f5484
  have hBridge21 : q11EdgeS005G016082F04AtanShifted.hi = N3.frac (2979210960174269376194643664728428447876363550234432370471169949785252131395090728300765784221213852924732747603007889583891627911053307716794921735192040205451215630389566783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3bef06416f1d6f0c
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (2979210960160858883861296350716911708531614867221274477463759791632692249898735412356990526261483969569135985077178690911953201944231626785357999184355254038572763605512659649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2979210960160858883861296350716911708531614867221274477463759791632692249898735412356990526261483969569135985077178690911953201944231626785357999184355254038572763605512659649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G016082F04AtanSeries.lo) = q11EdgeS005G016082F04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (2979210960174269376194643664728428447876363550234432370471169949785252131395090728300765784221213852924732747603007889583891627911053307716794921735192040205451215630389566783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2979210960174269376194643664728428447876363550234432370471169949785252131395090728300765784221213852924732747603007889583891627911053307716794921735192040205451215630389566783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G016082F04AtanSeries.hi) = q11EdgeS005G016082F04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G016082F04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_f81a989083b16343 : q11EdgeS005G016082F04AtanPositive.lo = N3.frac (20182162018286227553778324963136970009053069263697494187416612376887365022789610924307840163478673498561944078394845204826337587548678787690308850243422903938033704101756445377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G016082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_73671111eaedec6b : q11EdgeS005G016082F04AtanPositive.hi = N3.frac (20182162018299638046185397217114827603665190011657451682329821855521929831007103670089560594867927664579899291575084579877706858858763440321050868454814393869955747889265073471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G016082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082F04AtanPositive_exact : atanP q11EdgeS005G016082F04AtanMagnitude = q11EdgeS005G016082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G016082F04AtanMagnitude q11EdgeS005G016082F04AtanReduced q11EdgeS005G016082F04AtanShifted q11EdgeS005G016082F04AtanPositive
    q11EdgeS005G016082F04AtanReduced_exact q11EdgeS005G016082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082F04AtanMagnitude = N3.frac (859185439268984122229) (175999139655000000000) := by simp only [q11EdgeS005G016082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (175999139655000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 175999139655000000000 < (859185439268984122229 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G016082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G016082F04AtanShifted.lo = N3.frac (2979210960160858883861296350716911708531614867221274477463759791632692249898735412356990526261483969569135985077178690911953201944231626785357999184355254038572763605512659649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7067938b264f5484
  have hBridge24 : q11EdgeS005G016082F04AtanShifted.hi = N3.frac (2979210960174269376194643664728428447876363550234432370471169949785252131395090728300765784221213852924732747603007889583891627911053307716794921735192040205451215630389566783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3bef06416f1d6f0c
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2979210960174269376194643664728428447876363550234432370471169949785252131395090728300765784221213852924732747603007889583891627911053307716794921735192040205451215630389566783 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20182162018286227553778324963136970009053069263697494187416612376887365022789610924307840163478673498561944078394845204826337587548678787690308850243422903938033704101756445377 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G016082F04AtanShifted.hi) = N3.frac (20182162018286227553778324963136970009053069263697494187416612376887365022789610924307840163478673498561944078394845204826337587548678787690308850243422903938033704101756445377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2979210960160858883861296350716911708531614867221274477463759791632692249898735412356990526261483969569135985077178690911953201944231626785357999184355254038572763605512659649 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20182162018299638046185397217114827603665190011657451682329821855521929831007103670089560594867927664579899291575084579877706858858763440321050868454814393869955747889265073471 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G016082F04AtanShifted.lo) = N3.frac (20182162018299638046185397217114827603665190011657451682329821855521929831007103670089560594867927664579899291575084579877706858858763440321050868454814393869955747889265073471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G016082F04AtanPositive.lo = N3.frac (20182162018286227553778324963136970009053069263697494187416612376887365022789610924307840163478673498561944078394845204826337587548678787690308850243422903938033704101756445377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f81a989083b16343
  have hBridge46 : q11EdgeS005G016082F04AtanPositive.hi = N3.frac (20182162018299638046185397217114827603665190011657451682329821855521929831007103670089560594867927664579899291575084579877706858858763440321050868454814393869955747889265073471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_73671111eaedec6b
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (20182162018286227553778324963136970009053069263697494187416612376887365022789610924307840163478673498561944078394845204826337587548678787690308850243422903938033704101756445377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20182162018286227553778324963136970009053069263697494187416612376887365022789610924307840163478673498561944078394845204826337587548678787690308850243422903938033704101756445377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G016082F04AtanShifted.hi) = q11EdgeS005G016082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (20182162018299638046185397217114827603665190011657451682329821855521929831007103670089560594867927664579899291575084579877706858858763440321050868454814393869955747889265073471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20182162018299638046185397217114827603665190011657451682329821855521929831007103670089560594867927664579899291575084579877706858858763440321050868454814393869955747889265073471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G016082F04AtanShifted.lo) = q11EdgeS005G016082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G016082F04AtanValue_exact : atanI q11EdgeS005G016082F04AtanArgument = q11EdgeS005G016082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G016082F04AtanArgument q11EdgeS005G016082F04AtanMagnitude q11EdgeS005G016082F04AtanPositive q11EdgeS005G016082F04AtanValue
    q11EdgeS005G016082F04AtanMagnitude_exact q11EdgeS005G016082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082F04AtanArgument = N3.frac (859185439268984122229) (175999139655000000000) := by simp only [q11EdgeS005G016082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (175999139655000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 175999139655000000000 ≤ (859185439268984122229 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G016082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G016082F04AtanPositive.lo = N3.frac (20182162018286227553778324963136970009053069263697494187416612376887365022789610924307840163478673498561944078394845204826337587548678787690308850243422903938033704101756445377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f81a989083b16343
  have hBridge10 : q11EdgeS005G016082F04AtanPositive.hi = N3.frac (20182162018299638046185397217114827603665190011657451682329821855521929831007103670089560594867927664579899291575084579877706858858763440321050868454814393869955747889265073471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_73671111eaedec6b
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1504953535594 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (20182162018286227553778324963136970009053069263697494187416612376887365022789610924307840163478673498561944078394845204826337587548678787690308850243422903938033704101756445377 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4838437624863193134494209273556064089702673918205745217915273876877328128828134081550650881556577450236438931681382831703060601602417570248357169101148585672957197164899991552 rfl
  have hInt13 : (20182162018286227553778324963136970009053069263697494187416612376887365022789610924307840163478673498561944078394845204826337587548678787690308850243422903938033704101756445377 : Int) * 1099511627776 < ((1504953535594 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9906550368404977918980203715803856291457190178195240126312212090711706557076722450921039249325457825649730136971211508157958530508523182760361183425195606327042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS005G016082F04AtanPositive.lo) = N3.frac (1504953535594) 1099511627776 := root129_rdn_cert (1504953535594 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1504953535596 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (20182162018299638046185397217114827603665190011657451682329821855521929831007103670089560594867927664579899291575084579877706858858763440321050868454814393869955747889265073471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4838441967372724466659291197292954637458306321598953571650434049869003394854466651634733903665822661220354803088779607660193927874153919566131977616326182813317128443444330495 rfl
  have hInt17 : (20182162018299638046185397217114827603665190011657451682329821855521929831007103670089560594867927664579899291575084579877706858858763440321050868454814393869955747889265073471 : Int) * 1099511627776 ≤ (1504953535596 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9906546025895446586815121792066965743701557774802031772577051917720031291050389880836956227216212614665814265563814732200825204236786833442586374910018009186682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS005G016082F04AtanPositive.hi) = N3.frac (1504953535596) 1099511627776 := root129_rup_cert (1504953535596 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G016082F04AtanValue.lo = N3.frac (752476767797) (549755813888) := by simp only [q11EdgeS005G016082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G016082F04AtanValue.hi = N3.frac (376238383899) (274877906944) := by simp only [q11EdgeS005G016082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1504953535594 : Int) * 549755813888 = (752476767797 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G016082F04AtanPositive.lo) = q11EdgeS005G016082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1504953535596 : Int) * 274877906944 = (376238383899 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G016082F04AtanPositive.hi) = q11EdgeS005G016082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G016082F04 : EV := ⟨⟨((5237355775827 : Rat) / 1099511627776), ((5237355775835 : Rat) / 1099511627776)⟩, ⟨((1816137451041 : Rat) / 1099511627776), ((908068725521 : Rat) / 549755813888)⟩, ⟨((752476767797 : Rat) / 549755813888), ((376238383899 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS005G016082F04AtU_exact : edge q11EdgeS005G016082F04U q11EdgeS005G016082Y = q11EdgeS005G016082F04 := by
  refine q11Edge082_exact q11EdgeS005G016082F04U q11EdgeS005G016082Y q11EdgeS005G016082F04LogArgument q11EdgeS005G016082F04AtanArgument q11EdgeS005G016082F04LogValue q11EdgeS005G016082F04AtanValue q11EdgeS005G016082F04
    q11EdgeS005G016082F04LogArgument_exact q11EdgeS005G016082F04AtanArgument_exact q11EdgeS005G016082F04LogValue_exact q11EdgeS005G016082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082F04U = N3.frac (859185439268984122229) (168135417552297605000) := by simp only [q11EdgeS005G016082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G016082Y = N3.frac (35199827931000000) (33627083510459521) := by simp only [q11EdgeS005G016082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (168135417552297605000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 168135417552297605000 ≤ (859185439268984122229 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G016082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (33627083510459521 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 33627083510459521 ≤ (35199827931000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G016082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G016082F04LogValue.lo = N3.frac (1816137451041) (549755813888) := by simp only [q11EdgeS005G016082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G016082F04LogValue.hi = N3.frac (908068725521) (274877906944) := by simp only [q11EdgeS005G016082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (1816137451041 : Int) * (1099511627776 : Int) = (1816137451041 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082F04LogValue.lo) = N3.frac (1816137451041) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (908068725521 : Int) * (549755813888 : Int) = (908068725521 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082F04LogValue.hi) = N3.frac (908068725521) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G016082F04AtanValue.lo = N3.frac (752476767797) (549755813888) := by simp only [q11EdgeS005G016082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G016082F04AtanValue.hi = N3.frac (376238383899) (274877906944) := by simp only [q11EdgeS005G016082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((1816137451041 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (716625823265 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082F04LogValue.lo) - (1 : Rat)) = N3.frac (716625823265) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1274943769929132284705767424000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (859185439268984122229 : Int) * (716625823265 : Int) * (1274943769929132284705767424000 : Int) = (4246306708644389009466003530053 : Int) * 168135417552297605000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G016082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082F04LogValue.lo) - (1 : Rat))) = N3.frac (4246306708644389009466003530053) (1274943769929132284705767424000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (288854447874569033253650432 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (35199827931000000 : Int) * (752476767797 : Int) * (288854447874569033253650432 : Int) = (413860199195772530281359375 : Int) * 33627083510459521 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G016082Y * q11EdgeS005G016082F04AtanValue.lo) = N3.frac (413860199195772530281359375) (288854447874569033253650432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1274943769929132284705767424000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (288854447874569033253650432 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (36973369327944836256467255296000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((4246306708644389009466003530053 : Int) * 288854447874569033253650432 + (413860199195772530281359375 : Int) * 1274943769929132284705767424000) * (36973369327944836256467255296000 : Int) = (176117000047746165150528102371537 : Int) * 1274943769929132284705767424000 * 288854447874569033253650432 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G016082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G016082Y * q11EdgeS005G016082F04AtanValue.lo)) = N3.frac (176117000047746165150528102371537) (36973369327944836256467255296000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((908068725521 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (358312911633 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082F04LogValue.hi) - (1 : Rat)) = N3.frac (358312911633) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (92433423319862090641168138240000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (859185439268984122229 : Int) * (358312911633 : Int) * (92433423319862090641168138240000 : Int) = (307857236377147795905919747989957 : Int) * 168135417552297605000 * 549755813888 := by decide +kernel
  have hBridge67 : (q11EdgeS005G016082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082F04LogValue.hi) - (1 : Rat))) = N3.frac (307857236377147795905919747989957) (92433423319862090641168138240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (144427223937284516626825216 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (35199827931000000 : Int) * (376238383899 : Int) * (144427223937284516626825216 : Int) = (206930099598161263796390625 : Int) * 33627083510459521 * 274877906944 := by decide +kernel
  have hBridge72 : (q11EdgeS005G016082Y * q11EdgeS005G016082F04AtanValue.hi) = N3.frac (206930099598161263796390625) (144427223937284516626825216) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (92433423319862090641168138240000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (144427223937284516626825216 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (92433423319862090641168138240000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((307857236377147795905919747989957 : Int) * 144427223937284516626825216 + (206930099598161263796390625 : Int) * 92433423319862090641168138240000) * (92433423319862090641168138240000 : Int) = (440292500119971004735609747989957 : Int) * 92433423319862090641168138240000 * 144427223937284516626825216 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G016082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G016082Y * q11EdgeS005G016082F04AtanValue.hi)) = N3.frac (440292500119971004735609747989957) (92433423319862090641168138240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (36973369327944836256467255296000 : Nat) := by decide +kernel
  have hInt79 : (5237355775827 : Int) * 36973369327944836256467255296000 ≤ (176117000047746165150528102371537 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (176117000047746165150528102371537 : Int) * 1099511627776 < ((5237355775827 : Int)+1) * 36973369327944836256467255296000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G016082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G016082Y * q11EdgeS005G016082F04AtanValue.lo))) = N3.frac (5237355775827) 1099511627776 := root129_rdn_cert (5237355775827 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (92433423319862090641168138240000 : Nat) := by decide +kernel
  have hInt83 : ((5237355775835 : Int)-1) * 92433423319862090641168138240000 < (440292500119971004735609747989957 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (440292500119971004735609747989957 : Int) * 1099511627776 ≤ (5237355775835 : Int) * 92433423319862090641168138240000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G016082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G016082Y * q11EdgeS005G016082F04AtanValue.hi))) = N3.frac (5237355775835) 1099511627776 := root129_rup_cert (5237355775835 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G016082F04.g.lo = N3.frac (5237355775827) (1099511627776) := by simp only [q11EdgeS005G016082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (5237355775827 : Int) * 1099511627776 = (5237355775827 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G016082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G016082Y * q11EdgeS005G016082F04AtanValue.lo))) = q11EdgeS005G016082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G016082F04.g.hi = N3.frac (5237355775835) (1099511627776) := by simp only [q11EdgeS005G016082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (5237355775835 : Int) * 1099511627776 = (5237355775835 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G016082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G016082Y * q11EdgeS005G016082F04AtanValue.hi))) = q11EdgeS005G016082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G016082F04.l.lo = N3.frac (1816137451041) (1099511627776) := by simp only [q11EdgeS005G016082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1816137451041 : Int) * 1099511627776 = (1816137451041 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082F04LogValue.lo) = q11EdgeS005G016082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G016082F04.l.hi = N3.frac (908068725521) (549755813888) := by simp only [q11EdgeS005G016082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (908068725521 : Int) * 549755813888 = (908068725521 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082F04LogValue.hi) = q11EdgeS005G016082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G016082F04.a.lo = N3.frac (752476767797) (549755813888) := by simp only [q11EdgeS005G016082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (752476767797 : Int) * 549755813888 = (752476767797 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G016082F04AtanValue.lo = q11EdgeS005G016082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G016082F04.a.hi = N3.frac (376238383899) (274877906944) := by simp only [q11EdgeS005G016082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (376238383899 : Int) * 274877906944 = (376238383899 : Int) * 274877906944 := by decide +kernel
  have hBridge115 : q11EdgeS005G016082F04AtanValue.hi = q11EdgeS005G016082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G016082F04_exact : edge (q11EdgeS005G016082X + frequencyEdge 4) q11EdgeS005G016082Y = q11EdgeS005G016082F04 := by
  rw [q11EdgeS005G016082F04U_exact]
  exact q11EdgeS005G016082F04AtU_exact

end Li2Lean.P0.Q11Data
end
