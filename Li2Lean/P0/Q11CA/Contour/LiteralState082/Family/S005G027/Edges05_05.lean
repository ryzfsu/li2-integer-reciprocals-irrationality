/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G027.Coordinates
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

def q11EdgeS005G027082P05U : Rat := ((-5427307618750899659507 : Rat) / 6852499628122219722500)
def q11EdgeS005G027082P05LogArgument : Rat := ((49866687238448893588582150997299728535483049 : Rat) / 46956751153415159589945964120567977006250000)
def q11EdgeS005G027082P05AtanArgument : Rat := ((-5427307618750899659507 : Rat) / 4517855603037500000000)
theorem q11EdgeS005G027082P05U_exact : q11EdgeS005G027082X - pinnedEdge 5 = q11EdgeS005G027082P05U := by
  have hBridge1 : q11EdgeS005G027082X = N3.frac (1137259111712085195361) (13704999256244439445000) := by simp only [q11EdgeS005G027082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (6852499628122219722500 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1137259111712085195361 : Int) * 32 - (28 : Int) * 13704999256244439445000) * (6852499628122219722500 : Int) = (-5427307618750899659507 : Int) * 13704999256244439445000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G027082X - pinnedEdge 5) = N3.frac (-5427307618750899659507) (6852499628122219722500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G027082P05U = N3.frac (-5427307618750899659507) (6852499628122219722500) := by simp only [q11EdgeS005G027082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (6852499628122219722500 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (6852499628122219722500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-5427307618750899659507 : Int) * 6852499628122219722500 = (-5427307618750899659507 : Int) * 6852499628122219722500 := by decide +kernel
  have hBridge12 : (q11EdgeS005G027082X - pinnedEdge 5) = q11EdgeS005G027082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G027082P05LogArgument_exact : q11EdgeS005G027082P05U ^ 2 + q11EdgeS005G027082Y ^ 2 = q11EdgeS005G027082P05LogArgument := by
  have hBridge1 : q11EdgeS005G027082P05U = N3.frac (-5427307618750899659507) (6852499628122219722500) := by simp only [q11EdgeS005G027082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (6852499628122219722500 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (6852499628122219722500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (46956751153415159589945964120567977006250000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-5427307618750899659507 : Int) * (-5427307618750899659507 : Int) * (46956751153415159589945964120567977006250000 : Int) = (29455667988551560809355744747299728535483049 : Int) * 6852499628122219722500 * 6852499628122219722500 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082P05U * q11EdgeS005G027082P05U) = N3.frac (29455667988551560809355744747299728535483049) (46956751153415159589945964120567977006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P05U ^ 2) = (q11EdgeS005G027082P05U * q11EdgeS005G027082P05U) := pow_two q11EdgeS005G027082P05U
  have hBridge8 : (q11EdgeS005G027082P05U ^ 2) = N3.frac (29455667988551560809355744747299728535483049) (46956751153415159589945964120567977006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082Y = N3.frac (1807142241215000000) (2740999851248887889) := by simp only [q11EdgeS005G027082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (7513080184546425534391354259290876321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1807142241215000000 : Int) * (1807142241215000000 : Int) * (7513080184546425534391354259290876321 : Int) = (3265763079983573244676225000000000000 : Int) * 2740999851248887889 * 2740999851248887889 := by decide +kernel
  have hBridge14 : (q11EdgeS005G027082Y * q11EdgeS005G027082Y) = N3.frac (3265763079983573244676225000000000000) (7513080184546425534391354259290876321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G027082Y ^ 2) = (q11EdgeS005G027082Y * q11EdgeS005G027082Y) := pow_two q11EdgeS005G027082Y
  have hBridge16 : (q11EdgeS005G027082Y ^ 2) = N3.frac (3265763079983573244676225000000000000) (7513080184546425534391354259290876321) := hBridge15.trans hBridge14
  have hInt17 : (46956751153415159589945964120567977006250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (7513080184546425534391354259290876321 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (46956751153415159589945964120567977006250000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((29455667988551560809355744747299728535483049 : Int) * 7513080184546425534391354259290876321 + (3265763079983573244676225000000000000 : Int) * 46956751153415159589945964120567977006250000) * (46956751153415159589945964120567977006250000 : Int) = (49866687238448893588582150997299728535483049 : Int) * 46956751153415159589945964120567977006250000 * 7513080184546425534391354259290876321 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G027082P05U ^ 2) + (q11EdgeS005G027082Y ^ 2)) = N3.frac (49866687238448893588582150997299728535483049) (46956751153415159589945964120567977006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G027082P05LogArgument = N3.frac (49866687238448893588582150997299728535483049) (46956751153415159589945964120567977006250000) := by simp only [q11EdgeS005G027082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (46956751153415159589945964120567977006250000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (46956751153415159589945964120567977006250000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (49866687238448893588582150997299728535483049 : Int) * 46956751153415159589945964120567977006250000 = (49866687238448893588582150997299728535483049 : Int) * 46956751153415159589945964120567977006250000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G027082P05U ^ 2) + (q11EdgeS005G027082Y ^ 2)) = q11EdgeS005G027082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G027082P05AtanArgument_exact : q11EdgeS005G027082P05U / q11EdgeS005G027082Y = q11EdgeS005G027082P05AtanArgument := by
  have hBridge1 : q11EdgeS005G027082P05U = N3.frac (-5427307618750899659507) (6852499628122219722500) := by simp only [q11EdgeS005G027082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082Y = N3.frac (1807142241215000000) (2740999851248887889) := by simp only [q11EdgeS005G027082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (6852499628122219722500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4517855603037500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1807142241215000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-5427307618750899659507 : Int) * 2740999851248887889 * (4517855603037500000000 : Int) = (-5427307618750899659507 : Int) * 6852499628122219722500 * (1807142241215000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082P05U / q11EdgeS005G027082Y) = N3.frac (-5427307618750899659507) (4517855603037500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G027082P05AtanArgument = N3.frac (-5427307618750899659507) (4517855603037500000000) := by simp only [q11EdgeS005G027082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (4517855603037500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4517855603037500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-5427307618750899659507 : Int) * 4517855603037500000000 = (-5427307618750899659507 : Int) * 4517855603037500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G027082P05U / q11EdgeS005G027082Y) = q11EdgeS005G027082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G027082P05LogK : Int := 0
def q11EdgeS005G027082P05LogDown : Rat := ((1167648977209 : Rat) / 1099511627776)
def q11EdgeS005G027082P05LogUp : Rat := ((583824488605 : Rat) / 549755813888)
def q11EdgeS005G027082P05LogY : Rat := ((68137349433 : Rat) / 2267160604985)
theorem q11EdgeS005G027082P05LogK_exact : logRed q11EdgeS005G027082P05LogArgument = q11EdgeS005G027082P05LogK := by
  have hBridge1 : q11EdgeS005G027082P05LogArgument = N3.frac (49866687238448893588582150997299728535483049) (46956751153415159589945964120567977006250000) := by simp only [q11EdgeS005G027082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (46956751153415159589945964120567977006250000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (3307020205191029979445212713686016823339449 : Int) * 49866687238448893588582150997299728535483049 + (-3511958093623312328169276948202957077065682 : Int) * 46956751153415159589945964120567977006250000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G027082P05LogArgument.num = (49866687238448893588582150997299728535483049 : Int) ∧ q11EdgeS005G027082P05LogArgument.den = (46956751153415159589945964120567977006250000 : Nat) := N3.canonical hInt2 (3307020205191029979445212713686016823339449) (-3511958093623312328169276948202957077065682) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 49866687238448893588582150997299728535483049 := by decide +kernel
  have hInt6 : (49866687238448893588582150997299728535483049 : Nat) < 2 ^ (145 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 49866687238448893588582150997299728535483049 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 145 ≤ 46956751153415159589945964120567977006250000 := by decide +kernel
  have hInt9 : (46956751153415159589945964120567977006250000 : Nat) < 2 ^ (145 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 46956751153415159589945964120567977006250000 = 145 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (46956751153415159589945964120567977006250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (46956751153415159589945964120567977006250000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (49866687238448893588582150997299728535483049 : Int) * 1 * (46956751153415159589945964120567977006250000 : Int) = (49866687238448893588582150997299728535483049 : Int) * 46956751153415159589945964120567977006250000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G027082P05LogArgument / pow2z (0 : Int)) = N3.frac (49866687238448893588582150997299728535483049) (46956751153415159589945964120567977006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (46956751153415159589945964120567977006250000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (49866687238448893588582150997299728535483049 : Int) * 3 ≤ (4 : Int) * 46956751153415159589945964120567977006250000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G027082P05LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (46956751153415159589945964120567977006250000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 46956751153415159589945964120567977006250000 ≤ (49866687238448893588582150997299728535483049 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G027082P05LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 145 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G027082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G027082P05LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 49866687238448893588582150997299728535483049 : Int) - (Nat.log2 46956751153415159589945964120567977006250000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G027082P05LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G027082P05LogDown_exact : rdn (q11EdgeS005G027082P05LogArgument / pow2z q11EdgeS005G027082P05LogK) = q11EdgeS005G027082P05LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G027082P05LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G027082P05LogK]
  have hBridge8 : pow2z q11EdgeS005G027082P05LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082P05LogArgument = N3.frac (49866687238448893588582150997299728535483049) (46956751153415159589945964120567977006250000) := by simp only [q11EdgeS005G027082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (46956751153415159589945964120567977006250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (46956751153415159589945964120567977006250000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (49866687238448893588582150997299728535483049 : Int) * 1 * (46956751153415159589945964120567977006250000 : Int) = (49866687238448893588582150997299728535483049 : Int) * 46956751153415159589945964120567977006250000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082P05LogArgument / pow2z q11EdgeS005G027082P05LogK) = N3.frac (49866687238448893588582150997299728535483049) (46956751153415159589945964120567977006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (46956751153415159589945964120567977006250000 : Nat) := by decide +kernel
  have hInt17 : (1167648977209 : Int) * 46956751153415159589945964120567977006250000 ≤ (49866687238448893588582150997299728535483049 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (49866687238448893588582150997299728535483049 : Int) * 1099511627776 < ((1167648977209 : Int)+1) * 46956751153415159589945964120567977006250000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G027082P05LogArgument / pow2z q11EdgeS005G027082P05LogK)) = N3.frac (1167648977209) 1099511627776 := root129_rdn_cert (1167648977209 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G027082P05LogDown = N3.frac (1167648977209) (1099511627776) := by simp only [q11EdgeS005G027082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1167648977209 : Int) * 1099511627776 = (1167648977209 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G027082P05LogArgument / pow2z q11EdgeS005G027082P05LogK)) = q11EdgeS005G027082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G027082P05LogUp_exact : rup (q11EdgeS005G027082P05LogArgument / pow2z q11EdgeS005G027082P05LogK) = q11EdgeS005G027082P05LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G027082P05LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G027082P05LogK]
  have hBridge8 : pow2z q11EdgeS005G027082P05LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082P05LogArgument = N3.frac (49866687238448893588582150997299728535483049) (46956751153415159589945964120567977006250000) := by simp only [q11EdgeS005G027082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (46956751153415159589945964120567977006250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (46956751153415159589945964120567977006250000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (49866687238448893588582150997299728535483049 : Int) * 1 * (46956751153415159589945964120567977006250000 : Int) = (49866687238448893588582150997299728535483049 : Int) * 46956751153415159589945964120567977006250000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082P05LogArgument / pow2z q11EdgeS005G027082P05LogK) = N3.frac (49866687238448893588582150997299728535483049) (46956751153415159589945964120567977006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (46956751153415159589945964120567977006250000 : Nat) := by decide +kernel
  have hInt17 : ((1167648977210 : Int)-1) * 46956751153415159589945964120567977006250000 < (49866687238448893588582150997299728535483049 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (49866687238448893588582150997299728535483049 : Int) * 1099511627776 ≤ (1167648977210 : Int) * 46956751153415159589945964120567977006250000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G027082P05LogArgument / pow2z q11EdgeS005G027082P05LogK)) = N3.frac (1167648977210) 1099511627776 := root129_rup_cert (1167648977210 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G027082P05LogUp = N3.frac (583824488605) (549755813888) := by simp only [q11EdgeS005G027082P05LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1167648977210 : Int) * 549755813888 = (583824488605 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G027082P05LogArgument / pow2z q11EdgeS005G027082P05LogK)) = q11EdgeS005G027082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G027082P05LogY_exact : logCoordinate q11EdgeS005G027082P05LogDown = q11EdgeS005G027082P05LogY := by
  have hBridge1 : q11EdgeS005G027082P05LogDown = N3.frac (1167648977209) (1099511627776) := by simp only [q11EdgeS005G027082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1167648977209 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (68137349433 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G027082P05LogDown - (1 : Rat)) = N3.frac (68137349433) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1167648977209 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2267160604985 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G027082P05LogDown + (1 : Rat)) = N3.frac (2267160604985) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2267160604985 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2267160604985 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (68137349433 : Int) * 1099511627776 * (2267160604985 : Int) = (68137349433 : Int) * 1099511627776 * (2267160604985 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G027082P05LogDown - (1 : Rat)) / (q11EdgeS005G027082P05LogDown + (1 : Rat))) = N3.frac (68137349433) (2267160604985) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G027082P05LogDown = ((q11EdgeS005G027082P05LogDown - (1 : Rat)) / (q11EdgeS005G027082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G027082P05LogDown = N3.frac (68137349433) (2267160604985) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G027082P05LogY = N3.frac (68137349433) (2267160604985) := by simp only [q11EdgeS005G027082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2267160604985 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2267160604985 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (68137349433 : Int) * 2267160604985 = (68137349433 : Int) * 2267160604985 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G027082P05LogDown = q11EdgeS005G027082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G027082P05LogH0 : Rat := ((276340411313448823833696213876733982065608820171061686066021632885034220451829058820893651370900751896917427370878517497999068 : Rat) / 276257190168569812087616209032143332215542424057489094170658932952880474525879663248166875319800138144713398246918327861328125)
def q11EdgeS005G027082P05LogH1 : Rat := ((53775501612495428428465187844997512890072678600519450835027399958129610426042178390433869145172518061 : Rat) / 161239065325979548281938930464628225712925428093301345427378049809764400111252787560818512038902734375)
def q11EdgeS005G027082P05LogH2 : Rat := ((2092641060670935731419591154927495852179519866107609684560194257889639632608 : Rat) / 10456454312387395804608362611519840991164791446720608055272457316544845828125)
def q11EdgeS005G027082P05LogH3 : Rat := ((290821862780868609657513343669672380562930626713047 : Rat) / 2034322821817326121967315143639304584202349856398125)
def q11EdgeS005G027082P05LogH4 : Rat := ((56581973582245255984145876 : Rat) / 508861703670799169478172275)
def q11EdgeS005G027082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G027082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G027082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G027082P05LogP1 : Rat := ((4642698387754745421489 : Rat) / 5140017208795951206850225)
def q11EdgeS005G027082P05LogP2 : Rat := ((21554648319660512471454871527744608262977121 : Rat) / 26419776906718521064510586281029929664965582550625)
def q11EdgeS005G027082P05LogP3 : Rat := ((100071731002308393769886254675810066622720701205591686343108753169 : Rat) / 135798107953083062397511202747010921963179109697670234484057887227855140625)
def q11EdgeS005G027082P05LogP4 : Rat := ((464602864184243753826482840844669987188549802824383983941100864655961339384102169448641 : Rat) / 698004611800777265289778919760295349406603584819486343841463419089889177970791288142071480687890625)
def q11EdgeS005G027082P05LogP5 : Rat := ((2157010968494425431258770637207211415351327388701665817559340419948944199738356599612349417588420850283246449 : Rat) / 3587755716474932624514496221196666652149901611136222002216349778608837331504930691534634744412988807074199977232705556640625)
def q11EdgeS005G027082P05LogP6 : Rat := ((10014351345798370920769595038827164063226528591343815750397054548431114021001474160943127221612758386674513146468722369185767542561 : Rat) / 18441126123637201283057129517692798966712011611372738107989621031272546815844077358122232613329630539867835044433058993388237377968683859238525390625)
theorem q11EdgeS005G027082P05LogH6_exact : hsum (q11EdgeS005G027082P05LogY ^ 2) 6 0 = q11EdgeS005G027082P05LogH6 := by
  have hBridge1 : q11EdgeS005G027082P05LogY = N3.frac (68137349433) (2267160604985) := by simp only [q11EdgeS005G027082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2267160604985 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2267160604985 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5140017208795951206850225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68137349433 : Int) * (68137349433 : Int) * (5140017208795951206850225 : Int) = (4642698387754745421489 : Int) * 2267160604985 * 2267160604985 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082P05LogY * q11EdgeS005G027082P05LogY) = N3.frac (4642698387754745421489) (5140017208795951206850225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P05LogY ^ 2) = (q11EdgeS005G027082P05LogY * q11EdgeS005G027082P05LogY) := pow_two q11EdgeS005G027082P05LogY
  have hBridge8 : (q11EdgeS005G027082P05LogY ^ 2) = N3.frac (4642698387754745421489) (5140017208795951206850225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082P05LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G027082P05LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G027082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G027082P05LogH5_exact : hsum (q11EdgeS005G027082P05LogY ^ 2) 5 1 = q11EdgeS005G027082P05LogH5 := by
  have hBridge1 : q11EdgeS005G027082P05LogY = N3.frac (68137349433) (2267160604985) := by simp only [q11EdgeS005G027082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2267160604985 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2267160604985 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5140017208795951206850225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68137349433 : Int) * (68137349433 : Int) * (5140017208795951206850225 : Int) = (4642698387754745421489 : Int) * 2267160604985 * 2267160604985 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082P05LogY * q11EdgeS005G027082P05LogY) = N3.frac (4642698387754745421489) (5140017208795951206850225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P05LogY ^ 2) = (q11EdgeS005G027082P05LogY * q11EdgeS005G027082P05LogY) := pow_two q11EdgeS005G027082P05LogY
  have hBridge8 : (q11EdgeS005G027082P05LogY ^ 2) = N3.frac (4642698387754745421489) (5140017208795951206850225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082P05LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G027082P05LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G027082P05LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G027082P05LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5140017208795951206850225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4642698387754745421489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5140017208795951206850225 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G027082P05LogY ^ 2) * q11EdgeS005G027082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G027082P05LogY ^ 2) * q11EdgeS005G027082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G027082P05LogY ^ 2) * q11EdgeS005G027082P05LogH6)) = q11EdgeS005G027082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G027082P05LogY ^ 2) 5 0 q11EdgeS005G027082P05LogH6 q11EdgeS005G027082P05LogH5 q11EdgeS005G027082P05LogH6_exact hBridge32
theorem q11EdgeS005G027082P05LogH4_exact : hsum (q11EdgeS005G027082P05LogY ^ 2) 4 2 = q11EdgeS005G027082P05LogH4 := by
  have hBridge1 : q11EdgeS005G027082P05LogY = N3.frac (68137349433) (2267160604985) := by simp only [q11EdgeS005G027082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2267160604985 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2267160604985 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5140017208795951206850225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68137349433 : Int) * (68137349433 : Int) * (5140017208795951206850225 : Int) = (4642698387754745421489 : Int) * 2267160604985 * 2267160604985 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082P05LogY * q11EdgeS005G027082P05LogY) = N3.frac (4642698387754745421489) (5140017208795951206850225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P05LogY ^ 2) = (q11EdgeS005G027082P05LogY * q11EdgeS005G027082P05LogY) := pow_two q11EdgeS005G027082P05LogY
  have hBridge8 : (q11EdgeS005G027082P05LogY ^ 2) = N3.frac (4642698387754745421489) (5140017208795951206850225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082P05LogH4 = N3.frac (56581973582245255984145876) (508861703670799169478172275) := by simp only [q11EdgeS005G027082P05LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G027082P05LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G027082P05LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5140017208795951206850225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (56540189296755463275352475 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4642698387754745421489 : Int) * (1 : Int) * (56540189296755463275352475 : Int) = (4642698387754745421489 : Int) * 5140017208795951206850225 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G027082P05LogY ^ 2) * q11EdgeS005G027082P05LogH5) = N3.frac (4642698387754745421489) (56540189296755463275352475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (56540189296755463275352475 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (508861703670799169478172275 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 56540189296755463275352475 + (4642698387754745421489 : Int) * 9) * (508861703670799169478172275 : Int) = (56581973582245255984145876 : Int) * 9 * 56540189296755463275352475 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G027082P05LogY ^ 2) * q11EdgeS005G027082P05LogH5)) = N3.frac (56581973582245255984145876) (508861703670799169478172275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (508861703670799169478172275 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (508861703670799169478172275 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (56581973582245255984145876 : Int) * 508861703670799169478172275 = (56581973582245255984145876 : Int) * 508861703670799169478172275 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G027082P05LogY ^ 2) * q11EdgeS005G027082P05LogH5)) = q11EdgeS005G027082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G027082P05LogY ^ 2) 4 1 q11EdgeS005G027082P05LogH5 q11EdgeS005G027082P05LogH4 q11EdgeS005G027082P05LogH5_exact hBridge32
theorem q11EdgeS005G027082P05LogH3_exact : hsum (q11EdgeS005G027082P05LogY ^ 2) 3 3 = q11EdgeS005G027082P05LogH3 := by
  have hBridge1 : q11EdgeS005G027082P05LogY = N3.frac (68137349433) (2267160604985) := by simp only [q11EdgeS005G027082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2267160604985 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2267160604985 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5140017208795951206850225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68137349433 : Int) * (68137349433 : Int) * (5140017208795951206850225 : Int) = (4642698387754745421489 : Int) * 2267160604985 * 2267160604985 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082P05LogY * q11EdgeS005G027082P05LogY) = N3.frac (4642698387754745421489) (5140017208795951206850225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P05LogY ^ 2) = (q11EdgeS005G027082P05LogY * q11EdgeS005G027082P05LogY) := pow_two q11EdgeS005G027082P05LogY
  have hBridge8 : (q11EdgeS005G027082P05LogY ^ 2) = N3.frac (4642698387754745421489) (5140017208795951206850225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082P05LogH3 = N3.frac (290821862780868609657513343669672380562930626713047) (2034322821817326121967315143639304584202349856398125) := by simp only [q11EdgeS005G027082P05LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G027082P05LogH4 = N3.frac (56581973582245255984145876) (508861703670799169478172275) := by simp only [q11EdgeS005G027082P05LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5140017208795951206850225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (508861703670799169478172275 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (290617545973903731709616449091329226314621408056875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4642698387754745421489 : Int) * (56581973582245255984145876 : Int) * (290617545973903731709616449091329226314621408056875 : Int) = (29188115280696849699556368334736321187031236596 : Int) * 5140017208795951206850225 * 508861703670799169478172275 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G027082P05LogY ^ 2) * q11EdgeS005G027082P05LogH4) = N3.frac (29188115280696849699556368334736321187031236596) (290617545973903731709616449091329226314621408056875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (290617545973903731709616449091329226314621408056875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2034322821817326121967315143639304584202349856398125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 290617545973903731709616449091329226314621408056875 + (29188115280696849699556368334736321187031236596 : Int) * 7) * (2034322821817326121967315143639304584202349856398125 : Int) = (290821862780868609657513343669672380562930626713047 : Int) * 7 * 290617545973903731709616449091329226314621408056875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G027082P05LogY ^ 2) * q11EdgeS005G027082P05LogH4)) = N3.frac (290821862780868609657513343669672380562930626713047) (2034322821817326121967315143639304584202349856398125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2034322821817326121967315143639304584202349856398125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2034322821817326121967315143639304584202349856398125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (290821862780868609657513343669672380562930626713047 : Int) * 2034322821817326121967315143639304584202349856398125 = (290821862780868609657513343669672380562930626713047 : Int) * 2034322821817326121967315143639304584202349856398125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G027082P05LogY ^ 2) * q11EdgeS005G027082P05LogH4)) = q11EdgeS005G027082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G027082P05LogY ^ 2) 3 2 q11EdgeS005G027082P05LogH4 q11EdgeS005G027082P05LogH3 q11EdgeS005G027082P05LogH4_exact hBridge32
theorem q11EdgeS005G027082P05LogH2_exact : hsum (q11EdgeS005G027082P05LogY ^ 2) 2 4 = q11EdgeS005G027082P05LogH2 := by
  have hBridge1 : q11EdgeS005G027082P05LogY = N3.frac (68137349433) (2267160604985) := by simp only [q11EdgeS005G027082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2267160604985 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2267160604985 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5140017208795951206850225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68137349433 : Int) * (68137349433 : Int) * (5140017208795951206850225 : Int) = (4642698387754745421489 : Int) * 2267160604985 * 2267160604985 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082P05LogY * q11EdgeS005G027082P05LogY) = N3.frac (4642698387754745421489) (5140017208795951206850225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P05LogY ^ 2) = (q11EdgeS005G027082P05LogY * q11EdgeS005G027082P05LogY) := pow_two q11EdgeS005G027082P05LogY
  have hBridge8 : (q11EdgeS005G027082P05LogY ^ 2) = N3.frac (4642698387754745421489) (5140017208795951206850225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082P05LogH2 = N3.frac (2092641060670935731419591154927495852179519866107609684560194257889639632608) (10456454312387395804608362611519840991164791446720608055272457316544845828125) := by simp only [q11EdgeS005G027082P05LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G027082P05LogH3 = N3.frac (290821862780868609657513343669672380562930626713047) (2034322821817326121967315143639304584202349856398125) := by simp only [q11EdgeS005G027082P05LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5140017208795951206850225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2034322821817326121967315143639304584202349856398125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (10456454312387395804608362611519840991164791446720608055272457316544845828125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4642698387754745421489 : Int) * (290821862780868609657513343669672380562930626713047 : Int) * (10456454312387395804608362611519840991164791446720608055272457316544845828125 : Int) = (1350198193456570497918632623527653946561576763488073505702794580670466983 : Int) * 5140017208795951206850225 * 2034322821817326121967315143639304584202349856398125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G027082P05LogY ^ 2) * q11EdgeS005G027082P05LogH3) = N3.frac (1350198193456570497918632623527653946561576763488073505702794580670466983) (10456454312387395804608362611519840991164791446720608055272457316544845828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (10456454312387395804608362611519840991164791446720608055272457316544845828125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (10456454312387395804608362611519840991164791446720608055272457316544845828125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 10456454312387395804608362611519840991164791446720608055272457316544845828125 + (1350198193456570497918632623527653946561576763488073505702794580670466983 : Int) * 5) * (10456454312387395804608362611519840991164791446720608055272457316544845828125 : Int) = (2092641060670935731419591154927495852179519866107609684560194257889639632608 : Int) * 5 * 10456454312387395804608362611519840991164791446720608055272457316544845828125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G027082P05LogY ^ 2) * q11EdgeS005G027082P05LogH3)) = N3.frac (2092641060670935731419591154927495852179519866107609684560194257889639632608) (10456454312387395804608362611519840991164791446720608055272457316544845828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10456454312387395804608362611519840991164791446720608055272457316544845828125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (10456454312387395804608362611519840991164791446720608055272457316544845828125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2092641060670935731419591154927495852179519866107609684560194257889639632608 : Int) * 10456454312387395804608362611519840991164791446720608055272457316544845828125 = (2092641060670935731419591154927495852179519866107609684560194257889639632608 : Int) * 10456454312387395804608362611519840991164791446720608055272457316544845828125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G027082P05LogY ^ 2) * q11EdgeS005G027082P05LogH3)) = q11EdgeS005G027082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G027082P05LogY ^ 2) 2 3 q11EdgeS005G027082P05LogH3 q11EdgeS005G027082P05LogH2 q11EdgeS005G027082P05LogH3_exact hBridge32
theorem q11EdgeS005G027082P05LogH1_exact : hsum (q11EdgeS005G027082P05LogY ^ 2) 1 5 = q11EdgeS005G027082P05LogH1 := by
  have hBridge1 : q11EdgeS005G027082P05LogY = N3.frac (68137349433) (2267160604985) := by simp only [q11EdgeS005G027082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2267160604985 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2267160604985 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5140017208795951206850225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68137349433 : Int) * (68137349433 : Int) * (5140017208795951206850225 : Int) = (4642698387754745421489 : Int) * 2267160604985 * 2267160604985 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082P05LogY * q11EdgeS005G027082P05LogY) = N3.frac (4642698387754745421489) (5140017208795951206850225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P05LogY ^ 2) = (q11EdgeS005G027082P05LogY * q11EdgeS005G027082P05LogY) := pow_two q11EdgeS005G027082P05LogY
  have hBridge8 : (q11EdgeS005G027082P05LogY ^ 2) = N3.frac (4642698387754745421489) (5140017208795951206850225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082P05LogH1 = N3.frac (53775501612495428428465187844997512890072678600519450835027399958129610426042178390433869145172518061) (161239065325979548281938930464628225712925428093301345427378049809764400111252787560818512038902734375) := by simp only [q11EdgeS005G027082P05LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G027082P05LogH2 = N3.frac (2092641060670935731419591154927495852179519866107609684560194257889639632608) (10456454312387395804608362611519840991164791446720608055272457316544845828125) := by simp only [q11EdgeS005G027082P05LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5140017208795951206850225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (10456454312387395804608362611519840991164791446720608055272457316544845828125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (53746355108659849427312976821542741904308476031100448475792683269921466703750929186939504012967578125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4642698387754745421489 : Int) * (2092641060670935731419591154927495852179519866107609684560194257889639632608 : Int) * (53746355108659849427312976821542741904308476031100448475792683269921466703750929186939504012967578125 : Int) = (9715501278526333717403674484923661921400856473000786411572229402714574097083067831455044068313312 : Int) * 5140017208795951206850225 * 10456454312387395804608362611519840991164791446720608055272457316544845828125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G027082P05LogY ^ 2) * q11EdgeS005G027082P05LogH2) = N3.frac (9715501278526333717403674484923661921400856473000786411572229402714574097083067831455044068313312) (53746355108659849427312976821542741904308476031100448475792683269921466703750929186939504012967578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (53746355108659849427312976821542741904308476031100448475792683269921466703750929186939504012967578125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (161239065325979548281938930464628225712925428093301345427378049809764400111252787560818512038902734375 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 53746355108659849427312976821542741904308476031100448475792683269921466703750929186939504012967578125 + (9715501278526333717403674484923661921400856473000786411572229402714574097083067831455044068313312 : Int) * 3) * (161239065325979548281938930464628225712925428093301345427378049809764400111252787560818512038902734375 : Int) = (53775501612495428428465187844997512890072678600519450835027399958129610426042178390433869145172518061 : Int) * 3 * 53746355108659849427312976821542741904308476031100448475792683269921466703750929186939504012967578125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G027082P05LogY ^ 2) * q11EdgeS005G027082P05LogH2)) = N3.frac (53775501612495428428465187844997512890072678600519450835027399958129610426042178390433869145172518061) (161239065325979548281938930464628225712925428093301345427378049809764400111252787560818512038902734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (161239065325979548281938930464628225712925428093301345427378049809764400111252787560818512038902734375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (161239065325979548281938930464628225712925428093301345427378049809764400111252787560818512038902734375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (53775501612495428428465187844997512890072678600519450835027399958129610426042178390433869145172518061 : Int) * 161239065325979548281938930464628225712925428093301345427378049809764400111252787560818512038902734375 = (53775501612495428428465187844997512890072678600519450835027399958129610426042178390433869145172518061 : Int) * 161239065325979548281938930464628225712925428093301345427378049809764400111252787560818512038902734375 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G027082P05LogY ^ 2) * q11EdgeS005G027082P05LogH2)) = q11EdgeS005G027082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G027082P05LogY ^ 2) 1 4 q11EdgeS005G027082P05LogH2 q11EdgeS005G027082P05LogH1 q11EdgeS005G027082P05LogH2_exact hBridge32
theorem q11EdgeS005G027082P05LogH0_exact : hsum (q11EdgeS005G027082P05LogY ^ 2) 0 6 = q11EdgeS005G027082P05LogH0 := by
  have hBridge1 : q11EdgeS005G027082P05LogY = N3.frac (68137349433) (2267160604985) := by simp only [q11EdgeS005G027082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2267160604985 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2267160604985 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5140017208795951206850225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68137349433 : Int) * (68137349433 : Int) * (5140017208795951206850225 : Int) = (4642698387754745421489 : Int) * 2267160604985 * 2267160604985 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082P05LogY * q11EdgeS005G027082P05LogY) = N3.frac (4642698387754745421489) (5140017208795951206850225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P05LogY ^ 2) = (q11EdgeS005G027082P05LogY * q11EdgeS005G027082P05LogY) := pow_two q11EdgeS005G027082P05LogY
  have hBridge8 : (q11EdgeS005G027082P05LogY ^ 2) = N3.frac (4642698387754745421489) (5140017208795951206850225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082P05LogH0 = N3.frac (276340411313448823833696213876733982065608820171061686066021632885034220451829058820893651370900751896917427370878517497999068) (276257190168569812087616209032143332215542424057489094170658932952880474525879663248166875319800138144713398246918327861328125) := by simp only [q11EdgeS005G027082P05LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G027082P05LogH1 = N3.frac (53775501612495428428465187844997512890072678600519450835027399958129610426042178390433869145172518061) (161239065325979548281938930464628225712925428093301345427378049809764400111252787560818512038902734375) := by simp only [q11EdgeS005G027082P05LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5140017208795951206850225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (161239065325979548281938930464628225712925428093301345427378049809764400111252787560818512038902734375 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (276257190168569812087616209032143332215542424057489094170658932952880474525879663248166875319800138144713398246918327861328125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4642698387754745421489 : Int) * (53775501612495428428465187844997512890072678600519450835027399958129610426042178390433869145172518061 : Int) * (276257190168569812087616209032143332215542424057489094170658932952880474525879663248166875319800138144713398246918327861328125 : Int) = (83221144879011746080004844590649850066396113572591895362699932153745925949395572726776051100613752204029123960189636670943 : Int) * 5140017208795951206850225 * 161239065325979548281938930464628225712925428093301345427378049809764400111252787560818512038902734375 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G027082P05LogY ^ 2) * q11EdgeS005G027082P05LogH1) = N3.frac (83221144879011746080004844590649850066396113572591895362699932153745925949395572726776051100613752204029123960189636670943) (276257190168569812087616209032143332215542424057489094170658932952880474525879663248166875319800138144713398246918327861328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (276257190168569812087616209032143332215542424057489094170658932952880474525879663248166875319800138144713398246918327861328125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (276257190168569812087616209032143332215542424057489094170658932952880474525879663248166875319800138144713398246918327861328125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 276257190168569812087616209032143332215542424057489094170658932952880474525879663248166875319800138144713398246918327861328125 + (83221144879011746080004844590649850066396113572591895362699932153745925949395572726776051100613752204029123960189636670943 : Int) * 1) * (276257190168569812087616209032143332215542424057489094170658932952880474525879663248166875319800138144713398246918327861328125 : Int) = (276340411313448823833696213876733982065608820171061686066021632885034220451829058820893651370900751896917427370878517497999068 : Int) * 1 * 276257190168569812087616209032143332215542424057489094170658932952880474525879663248166875319800138144713398246918327861328125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G027082P05LogY ^ 2) * q11EdgeS005G027082P05LogH1)) = N3.frac (276340411313448823833696213876733982065608820171061686066021632885034220451829058820893651370900751896917427370878517497999068) (276257190168569812087616209032143332215542424057489094170658932952880474525879663248166875319800138144713398246918327861328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (276257190168569812087616209032143332215542424057489094170658932952880474525879663248166875319800138144713398246918327861328125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (276257190168569812087616209032143332215542424057489094170658932952880474525879663248166875319800138144713398246918327861328125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (276340411313448823833696213876733982065608820171061686066021632885034220451829058820893651370900751896917427370878517497999068 : Int) * 276257190168569812087616209032143332215542424057489094170658932952880474525879663248166875319800138144713398246918327861328125 = (276340411313448823833696213876733982065608820171061686066021632885034220451829058820893651370900751896917427370878517497999068 : Int) * 276257190168569812087616209032143332215542424057489094170658932952880474525879663248166875319800138144713398246918327861328125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G027082P05LogY ^ 2) * q11EdgeS005G027082P05LogH1)) = q11EdgeS005G027082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G027082P05LogY ^ 2) 0 5 q11EdgeS005G027082P05LogH1 q11EdgeS005G027082P05LogH0 q11EdgeS005G027082P05LogH1_exact hBridge32
theorem q11EdgeS005G027082P05LogP0_exact : (q11EdgeS005G027082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G027082P05LogP0 := by
  have hBridge1 : q11EdgeS005G027082P05LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G027082P05LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G027082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G027082P05LogP1_exact : (q11EdgeS005G027082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G027082P05LogP1 := by
  have hBridge1 : q11EdgeS005G027082P05LogP1 = N3.frac (4642698387754745421489) (5140017208795951206850225) := by simp only [q11EdgeS005G027082P05LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082P05LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G027082P05LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082P05LogY = N3.frac (68137349433) (2267160604985) := by simp only [q11EdgeS005G027082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2267160604985 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2267160604985 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5140017208795951206850225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (68137349433 : Int) * (68137349433 : Int) * (5140017208795951206850225 : Int) = (4642698387754745421489 : Int) * 2267160604985 * 2267160604985 := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082P05LogY * q11EdgeS005G027082P05LogY) = N3.frac (4642698387754745421489) (5140017208795951206850225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P05LogY ^ 2) = (q11EdgeS005G027082P05LogY * q11EdgeS005G027082P05LogY) := pow_two q11EdgeS005G027082P05LogY
  have hBridge10 : (q11EdgeS005G027082P05LogY ^ 2) = N3.frac (4642698387754745421489) (5140017208795951206850225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5140017208795951206850225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5140017208795951206850225 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (4642698387754745421489 : Int) * (5140017208795951206850225 : Int) = (4642698387754745421489 : Int) * 1 * 5140017208795951206850225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082P05LogP0 * (q11EdgeS005G027082P05LogY ^ 2)) = N3.frac (4642698387754745421489) (5140017208795951206850225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5140017208795951206850225 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5140017208795951206850225 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4642698387754745421489 : Int) * 5140017208795951206850225 = (4642698387754745421489 : Int) * 5140017208795951206850225 := by decide +kernel
  have hBridge19 : (q11EdgeS005G027082P05LogP0 * (q11EdgeS005G027082P05LogY ^ 2)) = q11EdgeS005G027082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P05LogY ^ 2) 0 q11EdgeS005G027082P05LogP0 q11EdgeS005G027082P05LogP1 q11EdgeS005G027082P05LogP0_exact hBridge19
theorem q11EdgeS005G027082P05LogP2_exact : (q11EdgeS005G027082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G027082P05LogP2 := by
  have hBridge1 : q11EdgeS005G027082P05LogP2 = N3.frac (21554648319660512471454871527744608262977121) (26419776906718521064510586281029929664965582550625) := by simp only [q11EdgeS005G027082P05LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082P05LogP1 = N3.frac (4642698387754745421489) (5140017208795951206850225) := by simp only [q11EdgeS005G027082P05LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082P05LogY = N3.frac (68137349433) (2267160604985) := by simp only [q11EdgeS005G027082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2267160604985 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2267160604985 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5140017208795951206850225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (68137349433 : Int) * (68137349433 : Int) * (5140017208795951206850225 : Int) = (4642698387754745421489 : Int) * 2267160604985 * 2267160604985 := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082P05LogY * q11EdgeS005G027082P05LogY) = N3.frac (4642698387754745421489) (5140017208795951206850225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P05LogY ^ 2) = (q11EdgeS005G027082P05LogY * q11EdgeS005G027082P05LogY) := pow_two q11EdgeS005G027082P05LogY
  have hBridge10 : (q11EdgeS005G027082P05LogY ^ 2) = N3.frac (4642698387754745421489) (5140017208795951206850225) := hBridge9.trans hBridge8
  have hInt11 : (5140017208795951206850225 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5140017208795951206850225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (26419776906718521064510586281029929664965582550625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4642698387754745421489 : Int) * (4642698387754745421489 : Int) * (26419776906718521064510586281029929664965582550625 : Int) = (21554648319660512471454871527744608262977121 : Int) * 5140017208795951206850225 * 5140017208795951206850225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082P05LogP1 * (q11EdgeS005G027082P05LogY ^ 2)) = N3.frac (21554648319660512471454871527744608262977121) (26419776906718521064510586281029929664965582550625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (26419776906718521064510586281029929664965582550625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (26419776906718521064510586281029929664965582550625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (21554648319660512471454871527744608262977121 : Int) * 26419776906718521064510586281029929664965582550625 = (21554648319660512471454871527744608262977121 : Int) * 26419776906718521064510586281029929664965582550625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G027082P05LogP1 * (q11EdgeS005G027082P05LogY ^ 2)) = q11EdgeS005G027082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P05LogY ^ 2) 1 q11EdgeS005G027082P05LogP1 q11EdgeS005G027082P05LogP2 q11EdgeS005G027082P05LogP1_exact hBridge19
theorem q11EdgeS005G027082P05LogP3_exact : (q11EdgeS005G027082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G027082P05LogP3 := by
  have hBridge1 : q11EdgeS005G027082P05LogP3 = N3.frac (100071731002308393769886254675810066622720701205591686343108753169) (135798107953083062397511202747010921963179109697670234484057887227855140625) := by simp only [q11EdgeS005G027082P05LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082P05LogP2 = N3.frac (21554648319660512471454871527744608262977121) (26419776906718521064510586281029929664965582550625) := by simp only [q11EdgeS005G027082P05LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082P05LogY = N3.frac (68137349433) (2267160604985) := by simp only [q11EdgeS005G027082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2267160604985 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2267160604985 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5140017208795951206850225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (68137349433 : Int) * (68137349433 : Int) * (5140017208795951206850225 : Int) = (4642698387754745421489 : Int) * 2267160604985 * 2267160604985 := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082P05LogY * q11EdgeS005G027082P05LogY) = N3.frac (4642698387754745421489) (5140017208795951206850225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P05LogY ^ 2) = (q11EdgeS005G027082P05LogY * q11EdgeS005G027082P05LogY) := pow_two q11EdgeS005G027082P05LogY
  have hBridge10 : (q11EdgeS005G027082P05LogY ^ 2) = N3.frac (4642698387754745421489) (5140017208795951206850225) := hBridge9.trans hBridge8
  have hInt11 : (26419776906718521064510586281029929664965582550625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5140017208795951206850225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (135798107953083062397511202747010921963179109697670234484057887227855140625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (21554648319660512471454871527744608262977121 : Int) * (4642698387754745421489 : Int) * (135798107953083062397511202747010921963179109697670234484057887227855140625 : Int) = (100071731002308393769886254675810066622720701205591686343108753169 : Int) * 26419776906718521064510586281029929664965582550625 * 5140017208795951206850225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082P05LogP2 * (q11EdgeS005G027082P05LogY ^ 2)) = N3.frac (100071731002308393769886254675810066622720701205591686343108753169) (135798107953083062397511202747010921963179109697670234484057887227855140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (135798107953083062397511202747010921963179109697670234484057887227855140625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (135798107953083062397511202747010921963179109697670234484057887227855140625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (100071731002308393769886254675810066622720701205591686343108753169 : Int) * 135798107953083062397511202747010921963179109697670234484057887227855140625 = (100071731002308393769886254675810066622720701205591686343108753169 : Int) * 135798107953083062397511202747010921963179109697670234484057887227855140625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G027082P05LogP2 * (q11EdgeS005G027082P05LogY ^ 2)) = q11EdgeS005G027082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P05LogY ^ 2) 2 q11EdgeS005G027082P05LogP2 q11EdgeS005G027082P05LogP3 q11EdgeS005G027082P05LogP2_exact hBridge19
theorem q11EdgeS005G027082P05LogP4_exact : (q11EdgeS005G027082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G027082P05LogP4 := by
  have hBridge1 : q11EdgeS005G027082P05LogP4 = N3.frac (464602864184243753826482840844669987188549802824383983941100864655961339384102169448641) (698004611800777265289778919760295349406603584819486343841463419089889177970791288142071480687890625) := by simp only [q11EdgeS005G027082P05LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082P05LogP3 = N3.frac (100071731002308393769886254675810066622720701205591686343108753169) (135798107953083062397511202747010921963179109697670234484057887227855140625) := by simp only [q11EdgeS005G027082P05LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082P05LogY = N3.frac (68137349433) (2267160604985) := by simp only [q11EdgeS005G027082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2267160604985 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2267160604985 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5140017208795951206850225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (68137349433 : Int) * (68137349433 : Int) * (5140017208795951206850225 : Int) = (4642698387754745421489 : Int) * 2267160604985 * 2267160604985 := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082P05LogY * q11EdgeS005G027082P05LogY) = N3.frac (4642698387754745421489) (5140017208795951206850225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P05LogY ^ 2) = (q11EdgeS005G027082P05LogY * q11EdgeS005G027082P05LogY) := pow_two q11EdgeS005G027082P05LogY
  have hBridge10 : (q11EdgeS005G027082P05LogY ^ 2) = N3.frac (4642698387754745421489) (5140017208795951206850225) := hBridge9.trans hBridge8
  have hInt11 : (135798107953083062397511202747010921963179109697670234484057887227855140625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5140017208795951206850225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (698004611800777265289778919760295349406603584819486343841463419089889177970791288142071480687890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (100071731002308393769886254675810066622720701205591686343108753169 : Int) * (4642698387754745421489 : Int) * (698004611800777265289778919760295349406603584819486343841463419089889177970791288142071480687890625 : Int) = (464602864184243753826482840844669987188549802824383983941100864655961339384102169448641 : Int) * 135798107953083062397511202747010921963179109697670234484057887227855140625 * 5140017208795951206850225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082P05LogP3 * (q11EdgeS005G027082P05LogY ^ 2)) = N3.frac (464602864184243753826482840844669987188549802824383983941100864655961339384102169448641) (698004611800777265289778919760295349406603584819486343841463419089889177970791288142071480687890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (698004611800777265289778919760295349406603584819486343841463419089889177970791288142071480687890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (698004611800777265289778919760295349406603584819486343841463419089889177970791288142071480687890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (464602864184243753826482840844669987188549802824383983941100864655961339384102169448641 : Int) * 698004611800777265289778919760295349406603584819486343841463419089889177970791288142071480687890625 = (464602864184243753826482840844669987188549802824383983941100864655961339384102169448641 : Int) * 698004611800777265289778919760295349406603584819486343841463419089889177970791288142071480687890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G027082P05LogP3 * (q11EdgeS005G027082P05LogY ^ 2)) = q11EdgeS005G027082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P05LogY ^ 2) 3 q11EdgeS005G027082P05LogP3 q11EdgeS005G027082P05LogP4 q11EdgeS005G027082P05LogP3_exact hBridge19
theorem q11EdgeS005G027082P05LogP5_exact : (q11EdgeS005G027082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G027082P05LogP5 := by
  have hBridge1 : q11EdgeS005G027082P05LogP5 = N3.frac (2157010968494425431258770637207211415351327388701665817559340419948944199738356599612349417588420850283246449) (3587755716474932624514496221196666652149901611136222002216349778608837331504930691534634744412988807074199977232705556640625) := by simp only [q11EdgeS005G027082P05LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082P05LogP4 = N3.frac (464602864184243753826482840844669987188549802824383983941100864655961339384102169448641) (698004611800777265289778919760295349406603584819486343841463419089889177970791288142071480687890625) := by simp only [q11EdgeS005G027082P05LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082P05LogY = N3.frac (68137349433) (2267160604985) := by simp only [q11EdgeS005G027082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2267160604985 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2267160604985 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5140017208795951206850225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (68137349433 : Int) * (68137349433 : Int) * (5140017208795951206850225 : Int) = (4642698387754745421489 : Int) * 2267160604985 * 2267160604985 := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082P05LogY * q11EdgeS005G027082P05LogY) = N3.frac (4642698387754745421489) (5140017208795951206850225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P05LogY ^ 2) = (q11EdgeS005G027082P05LogY * q11EdgeS005G027082P05LogY) := pow_two q11EdgeS005G027082P05LogY
  have hBridge10 : (q11EdgeS005G027082P05LogY ^ 2) = N3.frac (4642698387754745421489) (5140017208795951206850225) := hBridge9.trans hBridge8
  have hInt11 : (698004611800777265289778919760295349406603584819486343841463419089889177970791288142071480687890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5140017208795951206850225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3587755716474932624514496221196666652149901611136222002216349778608837331504930691534634744412988807074199977232705556640625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (464602864184243753826482840844669987188549802824383983941100864655961339384102169448641 : Int) * (4642698387754745421489 : Int) * (3587755716474932624514496221196666652149901611136222002216349778608837331504930691534634744412988807074199977232705556640625 : Int) = (2157010968494425431258770637207211415351327388701665817559340419948944199738356599612349417588420850283246449 : Int) * 698004611800777265289778919760295349406603584819486343841463419089889177970791288142071480687890625 * 5140017208795951206850225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082P05LogP4 * (q11EdgeS005G027082P05LogY ^ 2)) = N3.frac (2157010968494425431258770637207211415351327388701665817559340419948944199738356599612349417588420850283246449) (3587755716474932624514496221196666652149901611136222002216349778608837331504930691534634744412988807074199977232705556640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3587755716474932624514496221196666652149901611136222002216349778608837331504930691534634744412988807074199977232705556640625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3587755716474932624514496221196666652149901611136222002216349778608837331504930691534634744412988807074199977232705556640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2157010968494425431258770637207211415351327388701665817559340419948944199738356599612349417588420850283246449 : Int) * 3587755716474932624514496221196666652149901611136222002216349778608837331504930691534634744412988807074199977232705556640625 = (2157010968494425431258770637207211415351327388701665817559340419948944199738356599612349417588420850283246449 : Int) * 3587755716474932624514496221196666652149901611136222002216349778608837331504930691534634744412988807074199977232705556640625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G027082P05LogP4 * (q11EdgeS005G027082P05LogY ^ 2)) = q11EdgeS005G027082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P05LogY ^ 2) 4 q11EdgeS005G027082P05LogP4 q11EdgeS005G027082P05LogP5 q11EdgeS005G027082P05LogP4_exact hBridge19
theorem q11EdgeS005G027082P05LogP6_exact : (q11EdgeS005G027082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G027082P05LogP6 := by
  have hBridge1 : q11EdgeS005G027082P05LogP6 = N3.frac (10014351345798370920769595038827164063226528591343815750397054548431114021001474160943127221612758386674513146468722369185767542561) (18441126123637201283057129517692798966712011611372738107989621031272546815844077358122232613329630539867835044433058993388237377968683859238525390625) := by simp only [q11EdgeS005G027082P05LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082P05LogP5 = N3.frac (2157010968494425431258770637207211415351327388701665817559340419948944199738356599612349417588420850283246449) (3587755716474932624514496221196666652149901611136222002216349778608837331504930691534634744412988807074199977232705556640625) := by simp only [q11EdgeS005G027082P05LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082P05LogY = N3.frac (68137349433) (2267160604985) := by simp only [q11EdgeS005G027082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2267160604985 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2267160604985 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5140017208795951206850225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (68137349433 : Int) * (68137349433 : Int) * (5140017208795951206850225 : Int) = (4642698387754745421489 : Int) * 2267160604985 * 2267160604985 := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082P05LogY * q11EdgeS005G027082P05LogY) = N3.frac (4642698387754745421489) (5140017208795951206850225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P05LogY ^ 2) = (q11EdgeS005G027082P05LogY * q11EdgeS005G027082P05LogY) := pow_two q11EdgeS005G027082P05LogY
  have hBridge10 : (q11EdgeS005G027082P05LogY ^ 2) = N3.frac (4642698387754745421489) (5140017208795951206850225) := hBridge9.trans hBridge8
  have hInt11 : (3587755716474932624514496221196666652149901611136222002216349778608837331504930691534634744412988807074199977232705556640625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5140017208795951206850225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (18441126123637201283057129517692798966712011611372738107989621031272546815844077358122232613329630539867835044433058993388237377968683859238525390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2157010968494425431258770637207211415351327388701665817559340419948944199738356599612349417588420850283246449 : Int) * (4642698387754745421489 : Int) * (18441126123637201283057129517692798966712011611372738107989621031272546815844077358122232613329630539867835044433058993388237377968683859238525390625 : Int) = (10014351345798370920769595038827164063226528591343815750397054548431114021001474160943127221612758386674513146468722369185767542561 : Int) * 3587755716474932624514496221196666652149901611136222002216349778608837331504930691534634744412988807074199977232705556640625 * 5140017208795951206850225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082P05LogP5 * (q11EdgeS005G027082P05LogY ^ 2)) = N3.frac (10014351345798370920769595038827164063226528591343815750397054548431114021001474160943127221612758386674513146468722369185767542561) (18441126123637201283057129517692798966712011611372738107989621031272546815844077358122232613329630539867835044433058993388237377968683859238525390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (18441126123637201283057129517692798966712011611372738107989621031272546815844077358122232613329630539867835044433058993388237377968683859238525390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (18441126123637201283057129517692798966712011611372738107989621031272546815844077358122232613329630539867835044433058993388237377968683859238525390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (10014351345798370920769595038827164063226528591343815750397054548431114021001474160943127221612758386674513146468722369185767542561 : Int) * 18441126123637201283057129517692798966712011611372738107989621031272546815844077358122232613329630539867835044433058993388237377968683859238525390625 = (10014351345798370920769595038827164063226528591343815750397054548431114021001474160943127221612758386674513146468722369185767542561 : Int) * 18441126123637201283057129517692798966712011611372738107989621031272546815844077358122232613329630539867835044433058993388237377968683859238525390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G027082P05LogP5 * (q11EdgeS005G027082P05LogY ^ 2)) = q11EdgeS005G027082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P05LogY ^ 2) 5 q11EdgeS005G027082P05LogP5 q11EdgeS005G027082P05LogP6 q11EdgeS005G027082P05LogP5_exact hBridge19
def q11EdgeS005G027082P05LogPositive : QI := ⟨((66109455545 : Rat) / 1099511627776), ((66109455547 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G027082P05LogPositive_exact : logPos q11EdgeS005G027082P05LogArgument q11EdgeS005G027082P05LogK = q11EdgeS005G027082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G027082P05LogArgument q11EdgeS005G027082P05LogK q11EdgeS005G027082P05LogDown q11EdgeS005G027082P05LogUp q11EdgeS005G027082P05LogY q11EdgeS005G027082P05LogH0 q11EdgeS005G027082P05LogP6 q11EdgeS005G027082P05LogPositive
    q11EdgeS005G027082P05LogDown_exact q11EdgeS005G027082P05LogUp_exact q11EdgeS005G027082P05LogY_exact q11EdgeS005G027082P05LogH0_exact q11EdgeS005G027082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G027082P05LogDown = N3.frac (1167648977209) (1099511627776) := by simp only [q11EdgeS005G027082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G027082P05LogUp = N3.frac (583824488605) (549755813888) := by simp only [q11EdgeS005G027082P05LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G027082P05LogY = N3.frac (68137349433) (2267160604985) := by simp only [q11EdgeS005G027082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G027082P05LogH0 = N3.frac (276340411313448823833696213876733982065608820171061686066021632885034220451829058820893651370900751896917427370878517497999068) (276257190168569812087616209032143332215542424057489094170658932952880474525879663248166875319800138144713398246918327861328125) := by simp only [q11EdgeS005G027082P05LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G027082P05LogP6 = N3.frac (10014351345798370920769595038827164063226528591343815750397054548431114021001474160943127221612758386674513146468722369185767542561) (18441126123637201283057129517692798966712011611372738107989621031272546815844077358122232613329630539867835044433058993388237377968683859238525390625) := by simp only [q11EdgeS005G027082P05LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1167648977209 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G027082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2267160604985 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2267160604985 ≤ (68137349433 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G027082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2267160604985 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (276257190168569812087616209032143332215542424057489094170658932952880474525879663248166875319800138144713398246918327861328125 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (626319418394030929304767730295806298377023002546110393159990743269547049124487218369022083242275146545455003448918594605973253060595703125 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (68137349433 : Int) * (276340411313448823833696213876733982065608820171061686066021632885034220451829058820893651370900751896917427370878517497999068 : Int) * (626319418394030929304767730295806298377023002546110393159990743269547049124487218369022083242275146545455003448918594605973253060595703125 : Int) = (18829103168123409001919417604888126924789943311882488938078663108024820595089031724862741684790344019962700344316948034954167374624328444 : Int) * 2267160604985 * 276257190168569812087616209032143332215542424057489094170658932952880474525879663248166875319800138144713398246918327861328125 := by decide +kernel
  have hBridge21 : (q11EdgeS005G027082P05LogY * q11EdgeS005G027082P05LogH0) = N3.frac (18829103168123409001919417604888126924789943311882488938078663108024820595089031724862741684790344019962700344316948034954167374624328444) (626319418394030929304767730295806298377023002546110393159990743269547049124487218369022083242275146545455003448918594605973253060595703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (626319418394030929304767730295806298377023002546110393159990743269547049124487218369022083242275146545455003448918594605973253060595703125 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (626319418394030929304767730295806298377023002546110393159990743269547049124487218369022083242275146545455003448918594605973253060595703125 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (18829103168123409001919417604888126924789943311882488938078663108024820595089031724862741684790344019962700344316948034954167374624328444 : Int) * (626319418394030929304767730295806298377023002546110393159990743269547049124487218369022083242275146545455003448918594605973253060595703125 : Int) = (37658206336246818003838835209776253849579886623764977876157326216049641190178063449725483369580688039925400688633896069908334749248656888 : Int) * 1 * 626319418394030929304767730295806298377023002546110393159990743269547049124487218369022083242275146545455003448918594605973253060595703125 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G027082P05LogY * q11EdgeS005G027082P05LogH0)) = N3.frac (37658206336246818003838835209776253849579886623764977876157326216049641190178063449725483369580688039925400688633896069908334749248656888) (626319418394030929304767730295806298377023002546110393159990743269547049124487218369022083242275146545455003448918594605973253060595703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2267160604985 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (18441126123637201283057129517692798966712011611372738107989621031272546815844077358122232613329630539867835044433058993388237377968683859238525390625 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (41808994659070005169548019987649907366748787121106161635245713479360746843430793806669541395215302749993293061279038383784271368818271408695419806028658447265625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (68137349433 : Int) * (10014351345798370920769595038827164063226528591343815750397054548431114021001474160943127221612758386674513146468722369185767542561 : Int) * (41808994659070005169548019987649907366748787121106161635245713479360746843430793806669541395215302749993293061279038383784271368818271408695419806028658447265625 : Int) = (682351356993497415790623854442469680268486084063958832828373214260412837978443145512302340338802948003842633096091646074274274737788556717913 : Int) * 2267160604985 * 18441126123637201283057129517692798966712011611372738107989621031272546815844077358122232613329630539867835044433058993388237377968683859238525390625 := by decide +kernel
  have hBridge31 : (q11EdgeS005G027082P05LogY * q11EdgeS005G027082P05LogP6) = N3.frac (682351356993497415790623854442469680268486084063958832828373214260412837978443145512302340338802948003842633096091646074274274737788556717913) (41808994659070005169548019987649907366748787121106161635245713479360746843430793806669541395215302749993293061279038383784271368818271408695419806028658447265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2267160604985 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2267160604985 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (5140017208795951206850225 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (68137349433 : Int) * (68137349433 : Int) * (5140017208795951206850225 : Int) = (4642698387754745421489 : Int) * 2267160604985 * 2267160604985 := by decide +kernel
  have hBridge36 : (q11EdgeS005G027082P05LogY * q11EdgeS005G027082P05LogY) = N3.frac (4642698387754745421489) (5140017208795951206850225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G027082P05LogY ^ 2) = (q11EdgeS005G027082P05LogY * q11EdgeS005G027082P05LogY) := pow_two q11EdgeS005G027082P05LogY
  have hBridge38 : (q11EdgeS005G027082P05LogY ^ 2) = N3.frac (4642698387754745421489) (5140017208795951206850225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (5140017208795951206850225 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (5140017208795951206850225 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 5140017208795951206850225 - (4642698387754745421489 : Int) * 1) * (5140017208795951206850225 : Int) = (5135374510408196461428736 : Int) * 1 * 5140017208795951206850225 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G027082P05LogY ^ 2)) = N3.frac (5135374510408196461428736) (5140017208795951206850225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (41808994659070005169548019987649907366748787121106161635245713479360746843430793806669541395215302749993293061279038383784271368818271408695419806028658447265625 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (5140017208795951206850225 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (41771230864862245984621605644973623987311400113169792924360810397989895961517401868377936812219261044688952640942984715278468811208963547800408791449600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5135374510408196461428736 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (682351356993497415790623854442469680268486084063958832828373214260412837978443145512302340338802948003842633096091646074274274737788556717913 : Int) * 5140017208795951206850225 * (41771230864862245984621605644973623987311400113169792924360810397989895961517401868377936812219261044688952640942984715278468811208963547800408791449600000000000 : Int) = (682351356993497415790623854442469680268486084063958832828373214260412837978443145512302340338802948003842633096091646074274274737788556717913 : Int) * 41808994659070005169548019987649907366748787121106161635245713479360746843430793806669541395215302749993293061279038383784271368818271408695419806028658447265625 * (5135374510408196461428736 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G027082P05LogY * q11EdgeS005G027082P05LogP6) / ((1 : Rat) - (q11EdgeS005G027082P05LogY ^ 2))) = N3.frac (682351356993497415790623854442469680268486084063958832828373214260412837978443145512302340338802948003842633096091646074274274737788556717913) (41771230864862245984621605644973623987311400113169792924360810397989895961517401868377936812219261044688952640942984715278468811208963547800408791449600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (41771230864862245984621605644973623987311400113169792924360810397989895961517401868377936812219261044688952640942984715278468811208963547800408791449600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (20885615432431122992310802822486811993655700056584896462180405198994947980758700934188968406109630522344476320471492357639234405604481773900204395724800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (682351356993497415790623854442469680268486084063958832828373214260412837978443145512302340338802948003842633096091646074274274737788556717913 : Int) * (20885615432431122992310802822486811993655700056584896462180405198994947980758700934188968406109630522344476320471492357639234405604481773900204395724800000000000 : Int) = (682351356993497415790623854442469680268486084063958832828373214260412837978443145512302340338802948003842633096091646074274274737788556717913 : Int) * 1 * 41771230864862245984621605644973623987311400113169792924360810397989895961517401868377936812219261044688952640942984715278468811208963547800408791449600000000000 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G027082P05LogY * q11EdgeS005G027082P05LogP6) / ((1 : Rat) - (q11EdgeS005G027082P05LogY ^ 2)))) = N3.frac (682351356993497415790623854442469680268486084063958832828373214260412837978443145512302340338802948003842633096091646074274274737788556717913) (20885615432431122992310802822486811993655700056584896462180405198994947980758700934188968406109630522344476320471492357639234405604481773900204395724800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G027082P05LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G027082P05LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G027082P05LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G027082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((583824488605 : Int) * 1099511627776 - (1167648977209 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G027082P05LogUp - q11EdgeS005G027082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1167648977209 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1167648977209 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1167648977209 : Int) = (1 : Int) * 1099511627776 * (1167648977209 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G027082P05LogUp - q11EdgeS005G027082P05LogDown) / q11EdgeS005G027082P05LogDown) = N3.frac (1) (1167648977209) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (626319418394030929304767730295806298377023002546110393159990743269547049124487218369022083242275146545455003448918594605973253060595703125 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (20885615432431122992310802822486811993655700056584896462180405198994947980758700934188968406109630522344476320471492357639234405604481773900204395724800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (146199308027017860946175619757407683955589900396094275235262836392964635865310906539322778842767413656411334243300446503474640839231372417301430770073600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((37658206336246818003838835209776253849579886623764977876157326216049641190178063449725483369580688039925400688633896069908334749248656888 : Int) * 20885615432431122992310802822486811993655700056584896462180405198994947980758700934188968406109630522344476320471492357639234405604481773900204395724800000000000 - (682351356993497415790623854442469680268486084063958832828373214260412837978443145512302340338802948003842633096091646074274274737788556717913 : Int) * 626319418394030929304767730295806298377023002546110393159990743269547049124487218369022083242275146545455003448918594605973253060595703125) * (146199308027017860946175619757407683955589900396094275235262836392964635865310906539322778842767413656411334243300446503474640839231372417301430770073600000000000 : Int) = (8790408769402470214120458335946913068243298030362139312801863526823801745565599397795186780464404831079950060707019260881702304593691529245805933096332172407953 : Int) * 626319418394030929304767730295806298377023002546110393159990743269547049124487218369022083242275146545455003448918594605973253060595703125 * 20885615432431122992310802822486811993655700056584896462180405198994947980758700934188968406109630522344476320471492357639234405604481773900204395724800000000000 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G027082P05LogY * q11EdgeS005G027082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G027082P05LogY * q11EdgeS005G027082P05LogP6) / ((1 : Rat) - (q11EdgeS005G027082P05LogY ^ 2))))) = N3.frac (8790408769402470214120458335946913068243298030362139312801863526823801745565599397795186780464404831079950060707019260881702304593691529245805933096332172407953) (146199308027017860946175619757407683955589900396094275235262836392964635865310906539322778842767413656411334243300446503474640839231372417301430770073600000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G027082P05LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (146199308027017860946175619757407683955589900396094275235262836392964635865310906539322778842767413656411334243300446503474640839231372417301430770073600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (146199308027017860946175619757407683955589900396094275235262836392964635865310906539322778842767413656411334243300446503474640839231372417301430770073600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((8790408769402470214120458335946913068243298030362139312801863526823801745565599397795186780464404831079950060707019260881702304593691529245805933096332172407953 : Int) * 1 + (0 : Int) * 146199308027017860946175619757407683955589900396094275235262836392964635865310906539322778842767413656411334243300446503474640839231372417301430770073600000000000) * (146199308027017860946175619757407683955589900396094275235262836392964635865310906539322778842767413656411334243300446503474640839231372417301430770073600000000000 : Int) = (8790408769402470214120458335946913068243298030362139312801863526823801745565599397795186780464404831079950060707019260881702304593691529245805933096332172407953 : Int) * 146199308027017860946175619757407683955589900396094275235262836392964635865310906539322778842767413656411334243300446503474640839231372417301430770073600000000000 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G027082P05LogY * q11EdgeS005G027082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G027082P05LogY * q11EdgeS005G027082P05LogP6) / ((1 : Rat) - (q11EdgeS005G027082P05LogY ^ 2))))) + ((q11EdgeS005G027082P05LogK : Rat) * L2.lo)) = N3.frac (8790408769402470214120458335946913068243298030362139312801863526823801745565599397795186780464404831079950060707019260881702304593691529245805933096332172407953) (146199308027017860946175619757407683955589900396094275235262836392964635865310906539322778842767413656411334243300446503474640839231372417301430770073600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (626319418394030929304767730295806298377023002546110393159990743269547049124487218369022083242275146545455003448918594605973253060595703125 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (20885615432431122992310802822486811993655700056584896462180405198994947980758700934188968406109630522344476320471492357639234405604481773900204395724800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (29239861605403572189235123951481536791117980079218855047052567278592927173062181307864555768553482731282266848660089300694928167846274483460286154014720000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((37658206336246818003838835209776253849579886623764977876157326216049641190178063449725483369580688039925400688633896069908334749248656888 : Int) * 20885615432431122992310802822486811993655700056584896462180405198994947980758700934188968406109630522344476320471492357639234405604481773900204395724800000000000 + (682351356993497415790623854442469680268486084063958832828373214260412837978443145512302340338802948003842633096091646074274274737788556717913 : Int) * 626319418394030929304767730295806298377023002546110393159990743269547049124487218369022083242275146545455003448918594605973253060595703125) * (29239861605403572189235123951481536791117980079218855047052567278592927173062181307864555768553482731282266848660089300694928167846274483460286154014720000000000 : Int) = (1758081753880494044734675466771175377862406398511342967312133740743845081032564879488193302432521773650436565090052106587099833587794914857129155885074393291747 : Int) * 626319418394030929304767730295806298377023002546110393159990743269547049124487218369022083242275146545455003448918594605973253060595703125 * 20885615432431122992310802822486811993655700056584896462180405198994947980758700934188968406109630522344476320471492357639234405604481773900204395724800000000000 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G027082P05LogY * q11EdgeS005G027082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G027082P05LogY * q11EdgeS005G027082P05LogP6) / ((1 : Rat) - (q11EdgeS005G027082P05LogY ^ 2))))) = N3.frac (1758081753880494044734675466771175377862406398511342967312133740743845081032564879488193302432521773650436565090052106587099833587794914857129155885074393291747) (29239861605403572189235123951481536791117980079218855047052567278592927173062181307864555768553482731282266848660089300694928167846274483460286154014720000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (29239861605403572189235123951481536791117980079218855047052567278592927173062181307864555768553482731282266848660089300694928167846274483460286154014720000000000 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1167648977209 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (29239861605403572189235123951481536791117980079218855047052567278592927173062181307864555768553482731282266848660089300694928167846274483460286154014720000000000 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((1758081753880494044734675466771175377862406398511342967312133740743845081032564879488193302432521773650436565090052106587099833587794914857129155885074393291747 : Int) * 1167648977209 + (1 : Int) * 29239861605403572189235123951481536791117980079218855047052567278592927173062181307864555768553482731282266848660089300694928167846274483460286154014720000000000) * (29239861605403572189235123951481536791117980079218855047052567278592927173062181307864555768553482731282266848660089300694928167846274483460286154014720000000000 : Int) = (1758081753905535698670171413783610837758229632442794374893459880048598999524542762845032661600893767781309456659356185642251985515872293213688194267154393291747 : Int) * 29239861605403572189235123951481536791117980079218855047052567278592927173062181307864555768553482731282266848660089300694928167846274483460286154014720000000000 * 1167648977209 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G027082P05LogY * q11EdgeS005G027082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G027082P05LogY * q11EdgeS005G027082P05LogP6) / ((1 : Rat) - (q11EdgeS005G027082P05LogY ^ 2))))) + ((q11EdgeS005G027082P05LogUp - q11EdgeS005G027082P05LogDown) / q11EdgeS005G027082P05LogDown)) = N3.frac (1758081753905535698670171413783610837758229632442794374893459880048598999524542762845032661600893767781309456659356185642251985515872293213688194267154393291747) (29239861605403572189235123951481536791117980079218855047052567278592927173062181307864555768553482731282266848660089300694928167846274483460286154014720000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G027082P05LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (29239861605403572189235123951481536791117980079218855047052567278592927173062181307864555768553482731282266848660089300694928167846274483460286154014720000000000 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (29239861605403572189235123951481536791117980079218855047052567278592927173062181307864555768553482731282266848660089300694928167846274483460286154014720000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((1758081753905535698670171413783610837758229632442794374893459880048598999524542762845032661600893767781309456659356185642251985515872293213688194267154393291747 : Int) * 1 + (0 : Int) * 29239861605403572189235123951481536791117980079218855047052567278592927173062181307864555768553482731282266848660089300694928167846274483460286154014720000000000) * (29239861605403572189235123951481536791117980079218855047052567278592927173062181307864555768553482731282266848660089300694928167846274483460286154014720000000000 : Int) = (1758081753905535698670171413783610837758229632442794374893459880048598999524542762845032661600893767781309456659356185642251985515872293213688194267154393291747 : Int) * 29239861605403572189235123951481536791117980079218855047052567278592927173062181307864555768553482731282266848660089300694928167846274483460286154014720000000000 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G027082P05LogY * q11EdgeS005G027082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G027082P05LogY * q11EdgeS005G027082P05LogP6) / ((1 : Rat) - (q11EdgeS005G027082P05LogY ^ 2))))) + ((q11EdgeS005G027082P05LogUp - q11EdgeS005G027082P05LogDown) / q11EdgeS005G027082P05LogDown)) + ((q11EdgeS005G027082P05LogK : Rat) * L2.hi)) = N3.frac (1758081753905535698670171413783610837758229632442794374893459880048598999524542762845032661600893767781309456659356185642251985515872293213688194267154393291747) (29239861605403572189235123951481536791117980079218855047052567278592927173062181307864555768553482731282266848660089300694928167846274483460286154014720000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (146199308027017860946175619757407683955589900396094275235262836392964635865310906539322778842767413656411334243300446503474640839231372417301430770073600000000000 : Nat) := by decide +kernel
  have hInt113 : (66109455545 : Int) * 146199308027017860946175619757407683955589900396094275235262836392964635865310906539322778842767413656411334243300446503474640839231372417301430770073600000000000 ≤ (8790408769402470214120458335946913068243298030362139312801863526823801745565599397795186780464404831079950060707019260881702304593691529245805933096332172407953 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (8790408769402470214120458335946913068243298030362139312801863526823801745565599397795186780464404831079950060707019260881702304593691529245805933096332172407953 : Int) * 1099511627776 < ((66109455545 : Int)+1) * 146199308027017860946175619757407683955589900396094275235262836392964635865310906539322778842767413656411334243300446503474640839231372417301430770073600000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G027082P05LogY * q11EdgeS005G027082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G027082P05LogY * q11EdgeS005G027082P05LogP6) / ((1 : Rat) - (q11EdgeS005G027082P05LogY ^ 2))))) + ((q11EdgeS005G027082P05LogK : Rat) * L2.lo))) = N3.frac (66109455545) 1099511627776 := root129_rdn_cert (66109455545 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (29239861605403572189235123951481536791117980079218855047052567278592927173062181307864555768553482731282266848660089300694928167846274483460286154014720000000000 : Nat) := by decide +kernel
  have hInt117 : ((66109455547 : Int)-1) * 29239861605403572189235123951481536791117980079218855047052567278592927173062181307864555768553482731282266848660089300694928167846274483460286154014720000000000 < (1758081753905535698670171413783610837758229632442794374893459880048598999524542762845032661600893767781309456659356185642251985515872293213688194267154393291747 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (1758081753905535698670171413783610837758229632442794374893459880048598999524542762845032661600893767781309456659356185642251985515872293213688194267154393291747 : Int) * 1099511627776 ≤ (66109455547 : Int) * 29239861605403572189235123951481536791117980079218855047052567278592927173062181307864555768553482731282266848660089300694928167846274483460286154014720000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G027082P05LogY * q11EdgeS005G027082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G027082P05LogY * q11EdgeS005G027082P05LogP6) / ((1 : Rat) - (q11EdgeS005G027082P05LogY ^ 2))))) + ((q11EdgeS005G027082P05LogUp - q11EdgeS005G027082P05LogDown) / q11EdgeS005G027082P05LogDown)) + ((q11EdgeS005G027082P05LogK : Rat) * L2.hi))) = N3.frac (66109455547) 1099511627776 := root129_rup_cert (66109455547 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G027082P05LogPositive.lo = N3.frac (66109455545) (1099511627776) := by simp only [q11EdgeS005G027082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G027082P05LogPositive.hi = N3.frac (66109455547) (1099511627776) := by simp only [q11EdgeS005G027082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (66109455545 : Int) * 1099511627776 = (66109455545 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G027082P05LogY * q11EdgeS005G027082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G027082P05LogY * q11EdgeS005G027082P05LogP6) / ((1 : Rat) - (q11EdgeS005G027082P05LogY ^ 2))))) + ((q11EdgeS005G027082P05LogK : Rat) * L2.lo))) = q11EdgeS005G027082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (66109455547 : Int) * 1099511627776 = (66109455547 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G027082P05LogY * q11EdgeS005G027082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G027082P05LogY * q11EdgeS005G027082P05LogP6) / ((1 : Rat) - (q11EdgeS005G027082P05LogY ^ 2))))) + ((q11EdgeS005G027082P05LogUp - q11EdgeS005G027082P05LogDown) / q11EdgeS005G027082P05LogDown)) + ((q11EdgeS005G027082P05LogK : Rat) * L2.hi))) = q11EdgeS005G027082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G027082P05LogValue : QI := ⟨((66109455545 : Rat) / 1099511627776), ((66109455547 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G027082P05LogValue_exact : logI q11EdgeS005G027082P05LogArgument = q11EdgeS005G027082P05LogValue := by
  refine q11LogI082_exact q11EdgeS005G027082P05LogArgument q11EdgeS005G027082P05LogK q11EdgeS005G027082P05LogPositive q11EdgeS005G027082P05LogValue q11EdgeS005G027082P05LogK_exact q11EdgeS005G027082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G027082P05LogArgument = N3.frac (49866687238448893588582150997299728535483049) (46956751153415159589945964120567977006250000) := by simp only [q11EdgeS005G027082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (46956751153415159589945964120567977006250000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 46956751153415159589945964120567977006250000 < (49866687238448893588582150997299728535483049 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G027082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G027082P05LogPositive.lo = N3.frac (66109455545) (1099511627776) := by simp only [q11EdgeS005G027082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G027082P05LogPositive.hi = N3.frac (66109455547) (1099511627776) := by simp only [q11EdgeS005G027082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G027082P05LogValue.lo = N3.frac (66109455545) (1099511627776) := by simp only [q11EdgeS005G027082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G027082P05LogValue.hi = N3.frac (66109455547) (1099511627776) := by simp only [q11EdgeS005G027082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (66109455545 : Int) * 1099511627776 = (66109455545 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G027082P05LogPositive.lo = q11EdgeS005G027082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (66109455547 : Int) * 1099511627776 = (66109455547 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G027082P05LogPositive.hi = q11EdgeS005G027082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G027082P05AtanMagnitude : Rat := ((5427307618750899659507 : Rat) / 4517855603037500000000)
def q11EdgeS005G027082P05AtanReduced : Rat := ((4517855603037500000000 : Rat) / 5427307618750899659507)
def q11EdgeS005G027082P05AtanRatio : Rat := ((1789499555897301021479 : Rat) / 35262797284116098638028)
def q11EdgeS005G027082P05AtanDown : Rat := ((27898744869 : Rat) / 549755813888)
def q11EdgeS005G027082P05AtanUp : Rat := ((55797489739 : Rat) / 1099511627776)
def q11EdgeS005G027082P05AtanIndex : Nat := 3
theorem q11EdgeS005G027082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G027082P05AtanArgument = q11EdgeS005G027082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS005G027082P05AtanArgument = N3.frac (-5427307618750899659507) (4517855603037500000000) := by simp only [q11EdgeS005G027082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (4517855603037500000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-5427307618750899659507 : Int) * 1 < (0 : Int) * 4517855603037500000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G027082P05AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G027082P05AtanArgument) = N3.frac (5427307618750899659507) (4517855603037500000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-5427307618750899659507) (4517855603037500000000))
  have hBridge8 : q11EdgeS005G027082P05AtanMagnitude = N3.frac (5427307618750899659507) (4517855603037500000000) := by simp only [q11EdgeS005G027082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (4517855603037500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (4517855603037500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (5427307618750899659507 : Int) * 4517855603037500000000 = (5427307618750899659507 : Int) * 4517855603037500000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G027082P05AtanArgument) = q11EdgeS005G027082P05AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G027082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS005G027082P05AtanMagnitude = q11EdgeS005G027082P05AtanReduced := by
  have hBridge1 : q11EdgeS005G027082P05AtanMagnitude = N3.frac (5427307618750899659507) (4517855603037500000000) := by simp only [q11EdgeS005G027082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (4517855603037500000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 4517855603037500000000 < (5427307618750899659507 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G027082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4517855603037500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (5427307618750899659507 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (5427307618750899659507 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 4517855603037500000000 * (5427307618750899659507 : Int) = (4517855603037500000000 : Int) * 1 * (5427307618750899659507 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G027082P05AtanMagnitude) = N3.frac (4517855603037500000000) (5427307618750899659507) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G027082P05AtanReduced = N3.frac (4517855603037500000000) (5427307618750899659507) := by simp only [q11EdgeS005G027082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (5427307618750899659507 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5427307618750899659507 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (4517855603037500000000 : Int) * 5427307618750899659507 = (4517855603037500000000 : Int) * 5427307618750899659507 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G027082P05AtanMagnitude) = q11EdgeS005G027082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G027082P05AtanIndex_exact : atIdx q11EdgeS005G027082P05AtanReduced = q11EdgeS005G027082P05AtanIndex := by
  have hBridge1 : q11EdgeS005G027082P05AtanReduced = N3.frac (4517855603037500000000) (5427307618750899659507) := by simp only [q11EdgeS005G027082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (5427307618750899659507 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 5427307618750899659507 ≤ (4517855603037500000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G027082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (5427307618750899659507 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 5427307618750899659507 ≤ (4517855603037500000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G027082P05AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (5427307618750899659507 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 5427307618750899659507 ≤ (4517855603037500000000 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G027082P05AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G027082P05AtanIndex]
theorem q11EdgeS005G027082P05AtanRatio_exact : (q11EdgeS005G027082P05AtanReduced - (q11EdgeS005G027082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS005G027082P05AtanReduced * ((q11EdgeS005G027082P05AtanIndex : Rat) / 4)) = q11EdgeS005G027082P05AtanRatio := by
  have hBridge1 : q11EdgeS005G027082P05AtanReduced = N3.frac (4517855603037500000000) (5427307618750899659507) := by simp only [q11EdgeS005G027082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G027082P05AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G027082P05AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G027082P05AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G027082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5427307618750899659507 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (21709230475003598638028 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((4517855603037500000000 : Int) * 4 - (3 : Int) * 5427307618750899659507) * (21709230475003598638028 : Int) = (1789499555897301021479 : Int) * 5427307618750899659507 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G027082P05AtanReduced - ((q11EdgeS005G027082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (1789499555897301021479) (21709230475003598638028) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5427307618750899659507 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (5427307618750899659507 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4517855603037500000000 : Int) * (3 : Int) * (5427307618750899659507 : Int) = (3388391702278125000000 : Int) * 5427307618750899659507 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G027082P05AtanReduced * ((q11EdgeS005G027082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (3388391702278125000000) (5427307618750899659507) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (5427307618750899659507 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5427307618750899659507 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 5427307618750899659507 + (3388391702278125000000 : Int) * 1) * (5427307618750899659507 : Int) = (8815699321029024659507 : Int) * 1 * 5427307618750899659507 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G027082P05AtanReduced * ((q11EdgeS005G027082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (8815699321029024659507) (5427307618750899659507) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (21709230475003598638028 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (5427307618750899659507 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (35262797284116098638028 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8815699321029024659507 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1789499555897301021479 : Int) * 5427307618750899659507 * (35262797284116098638028 : Int) = (1789499555897301021479 : Int) * 21709230475003598638028 * (8815699321029024659507 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G027082P05AtanReduced - ((q11EdgeS005G027082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G027082P05AtanReduced * ((q11EdgeS005G027082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1789499555897301021479) (35262797284116098638028) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G027082P05AtanRatio = N3.frac (1789499555897301021479) (35262797284116098638028) := by simp only [q11EdgeS005G027082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (35262797284116098638028 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (35262797284116098638028 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (1789499555897301021479 : Int) * 35262797284116098638028 = (1789499555897301021479 : Int) * 35262797284116098638028 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G027082P05AtanReduced - ((q11EdgeS005G027082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G027082P05AtanReduced * ((q11EdgeS005G027082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G027082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G027082P05AtanDown_exact : rdn q11EdgeS005G027082P05AtanRatio = q11EdgeS005G027082P05AtanDown := by
  have hBridge1 : q11EdgeS005G027082P05AtanRatio = N3.frac (1789499555897301021479) (35262797284116098638028) := by simp only [q11EdgeS005G027082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (35262797284116098638028 : Nat) := by decide +kernel
  have hInt3 : (55797489738 : Int) * 35262797284116098638028 ≤ (1789499555897301021479 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (1789499555897301021479 : Int) * 1099511627776 < ((55797489738 : Int)+1) * 35262797284116098638028 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G027082P05AtanRatio) = N3.frac (55797489738) 1099511627776 := root129_rdn_cert (55797489738 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G027082P05AtanDown = N3.frac (27898744869) (549755813888) := by simp only [q11EdgeS005G027082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (55797489738 : Int) * 549755813888 = (27898744869 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G027082P05AtanRatio) = q11EdgeS005G027082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G027082P05AtanUp_exact : rup q11EdgeS005G027082P05AtanRatio = q11EdgeS005G027082P05AtanUp := by
  have hBridge1 : q11EdgeS005G027082P05AtanRatio = N3.frac (1789499555897301021479) (35262797284116098638028) := by simp only [q11EdgeS005G027082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (35262797284116098638028 : Nat) := by decide +kernel
  have hInt3 : ((55797489739 : Int)-1) * 35262797284116098638028 < (1789499555897301021479 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (1789499555897301021479 : Int) * 1099511627776 ≤ (55797489739 : Int) * 35262797284116098638028 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G027082P05AtanRatio) = N3.frac (55797489739) 1099511627776 := root129_rup_cert (55797489739 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G027082P05AtanUp = N3.frac (55797489739) (1099511627776) := by simp only [q11EdgeS005G027082P05AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (55797489739 : Int) * 1099511627776 = (55797489739 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G027082P05AtanRatio) = q11EdgeS005G027082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G027082P05AtanH0 : Rat := ((970033291332269110751869068404473470771144521187368270916113688442349823238475300105307874744001432650472517626789239093 : Rat) / (385 * 2 ^ 390))
def q11EdgeS005G027082P05AtanH1 : Rat := ((3207369725414063519602785315221796135173613444661207148710904332689495804739867968371393888337481 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS005G027082P05AtanH2 : Rat := ((2121835379341499992801369641010393491551519933515369974099920898820449413 : Rat) / (385 * 2 ^ 234))
def q11EdgeS005G027082P05AtanH3 : Rat := ((1002774017562416016458465566292590493355680919191 : Rat) / (77 * 2 ^ 156))
def q11EdgeS005G027082P05AtanH4 : Rat := ((3317540944252840245997535 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G027082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G027082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G027082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G027082P05AtanP1 : Rat := ((778339965265553827161 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G027082P05AtanP2 : Rat := ((605813101529583538146736413849854261319921 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G027082P05AtanP3 : Rat := ((471528548401953485201163356837450372910557330058354628960174281 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G027082P05AtanP4 : Rat := ((367009513984893492246911083684014939318179004307918327600947971450374571169111446241 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G027082P05AtanP5 : Rat := ((285658172367129792327375563037858178381148680411001610823024396056951856350942543509271036262029257151801 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G027082P05AtanP6 : Rat := ((222339171958053390642454695386099542431837471372353042841442777824504053308671850205933291898204266005139070887779585893866961 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G027082P05AtanH6_exact : hsum (-q11EdgeS005G027082P05AtanDown ^ 2) 6 0 = q11EdgeS005G027082P05AtanH6 := by
  have hBridge1 : q11EdgeS005G027082P05AtanDown = N3.frac (27898744869) (549755813888) := by simp only [q11EdgeS005G027082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27898744869 : Int) * (27898744869 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (778339965265553827161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G027082P05AtanDown * q11EdgeS005G027082P05AtanDown) = N3.frac (778339965265553827161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P05AtanDown ^ 2) = (q11EdgeS005G027082P05AtanDown * q11EdgeS005G027082P05AtanDown) := pow_two q11EdgeS005G027082P05AtanDown
  have hBridge8 : (q11EdgeS005G027082P05AtanDown ^ 2) = N3.frac (778339965265553827161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082P05AtanDown ^ 2)) = N3.frac (-778339965265553827161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (778339965265553827161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082P05AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G027082P05AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G027082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G027082P05AtanH5_exact : hsum (-q11EdgeS005G027082P05AtanDown ^ 2) 5 1 = q11EdgeS005G027082P05AtanH5 := by
  have hBridge1 : q11EdgeS005G027082P05AtanDown = N3.frac (27898744869) (549755813888) := by simp only [q11EdgeS005G027082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27898744869 : Int) * (27898744869 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (778339965265553827161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G027082P05AtanDown * q11EdgeS005G027082P05AtanDown) = N3.frac (778339965265553827161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P05AtanDown ^ 2) = (q11EdgeS005G027082P05AtanDown * q11EdgeS005G027082P05AtanDown) := pow_two q11EdgeS005G027082P05AtanDown
  have hBridge8 : (q11EdgeS005G027082P05AtanDown ^ 2) = N3.frac (778339965265553827161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082P05AtanDown ^ 2)) = N3.frac (-778339965265553827161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (778339965265553827161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082P05AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G027082P05AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G027082P05AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G027082P05AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-778339965265553827161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G027082P05AtanDown ^ 2)) * q11EdgeS005G027082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G027082P05AtanDown ^ 2)) * q11EdgeS005G027082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G027082P05AtanDown ^ 2)) * q11EdgeS005G027082P05AtanH6)) = q11EdgeS005G027082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G027082P05AtanDown ^ 2) 5 0 q11EdgeS005G027082P05AtanH6 q11EdgeS005G027082P05AtanH5 q11EdgeS005G027082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_89dedef2fdfe3262 : q11EdgeS005G027082P05AtanH4 = N3.frac (3317540944252840245997535) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G027082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P05AtanH4_exact : hsum (-q11EdgeS005G027082P05AtanDown ^ 2) 4 2 = q11EdgeS005G027082P05AtanH4 := by
  have hBridge1 : q11EdgeS005G027082P05AtanDown = N3.frac (27898744869) (549755813888) := by simp only [q11EdgeS005G027082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27898744869 : Int) * (27898744869 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (778339965265553827161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G027082P05AtanDown * q11EdgeS005G027082P05AtanDown) = N3.frac (778339965265553827161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P05AtanDown ^ 2) = (q11EdgeS005G027082P05AtanDown * q11EdgeS005G027082P05AtanDown) := pow_two q11EdgeS005G027082P05AtanDown
  have hBridge8 : (q11EdgeS005G027082P05AtanDown ^ 2) = N3.frac (778339965265553827161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082P05AtanDown ^ 2)) = N3.frac (-778339965265553827161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (778339965265553827161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082P05AtanH4 = N3.frac (3317540944252840245997535) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_89dedef2fdfe3262
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G027082P05AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G027082P05AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-778339965265553827161 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-778339965265553827161 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G027082P05AtanDown ^ 2)) * q11EdgeS005G027082P05AtanH5) = N3.frac (-778339965265553827161) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-778339965265553827161 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3317540944252840245997535 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G027082P05AtanDown ^ 2)) * q11EdgeS005G027082P05AtanH5)) = N3.frac (3317540944252840245997535) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3317540944252840245997535 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3317540944252840245997535 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G027082P05AtanDown ^ 2)) * q11EdgeS005G027082P05AtanH5)) = q11EdgeS005G027082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G027082P05AtanDown ^ 2) 4 1 q11EdgeS005G027082P05AtanH5 q11EdgeS005G027082P05AtanH4 q11EdgeS005G027082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ba3b7cd84f019b49 : q11EdgeS005G027082P05AtanH3 = N3.frac (1002774017562416016458465566292590493355680919191) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G027082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P05AtanH3_exact : hsum (-q11EdgeS005G027082P05AtanDown ^ 2) 3 3 = q11EdgeS005G027082P05AtanH3 := by
  have hBridge1 : q11EdgeS005G027082P05AtanDown = N3.frac (27898744869) (549755813888) := by simp only [q11EdgeS005G027082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27898744869 : Int) * (27898744869 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (778339965265553827161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G027082P05AtanDown * q11EdgeS005G027082P05AtanDown) = N3.frac (778339965265553827161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P05AtanDown ^ 2) = (q11EdgeS005G027082P05AtanDown * q11EdgeS005G027082P05AtanDown) := pow_two q11EdgeS005G027082P05AtanDown
  have hBridge8 : (q11EdgeS005G027082P05AtanDown ^ 2) = N3.frac (778339965265553827161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082P05AtanDown ^ 2)) = N3.frac (-778339965265553827161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (778339965265553827161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082P05AtanH3 = N3.frac (1002774017562416016458465566292590493355680919191) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ba3b7cd84f019b49
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G027082P05AtanH4 = N3.frac (3317540944252840245997535) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_89dedef2fdfe3262
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-778339965265553827161 : Int) * (3317540944252840245997535 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-286908300368534258081108028550583236824672015 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G027082P05AtanDown ^ 2)) * q11EdgeS005G027082P05AtanH4) = N3.frac (-286908300368534258081108028550583236824672015) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-286908300368534258081108028550583236824672015 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1002774017562416016458465566292590493355680919191 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G027082P05AtanDown ^ 2)) * q11EdgeS005G027082P05AtanH4)) = N3.frac (1002774017562416016458465566292590493355680919191) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1002774017562416016458465566292590493355680919191 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1002774017562416016458465566292590493355680919191 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G027082P05AtanDown ^ 2)) * q11EdgeS005G027082P05AtanH4)) = q11EdgeS005G027082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G027082P05AtanDown ^ 2) 3 2 q11EdgeS005G027082P05AtanH4 q11EdgeS005G027082P05AtanH3 q11EdgeS005G027082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6672f6a83b4f97fd : q11EdgeS005G027082P05AtanH2 = N3.frac (2121835379341499992801369641010393491551519933515369974099920898820449413) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G027082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P05AtanH2_exact : hsum (-q11EdgeS005G027082P05AtanDown ^ 2) 2 4 = q11EdgeS005G027082P05AtanH2 := by
  have hBridge1 : q11EdgeS005G027082P05AtanDown = N3.frac (27898744869) (549755813888) := by simp only [q11EdgeS005G027082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27898744869 : Int) * (27898744869 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (778339965265553827161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G027082P05AtanDown * q11EdgeS005G027082P05AtanDown) = N3.frac (778339965265553827161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P05AtanDown ^ 2) = (q11EdgeS005G027082P05AtanDown * q11EdgeS005G027082P05AtanDown) := pow_two q11EdgeS005G027082P05AtanDown
  have hBridge8 : (q11EdgeS005G027082P05AtanDown ^ 2) = N3.frac (778339965265553827161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082P05AtanDown ^ 2)) = N3.frac (-778339965265553827161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (778339965265553827161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082P05AtanH2 = N3.frac (2121835379341499992801369641010393491551519933515369974099920898820449413) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6672f6a83b4f97fd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G027082P05AtanH3 = N3.frac (1002774017562416016458465566292590493355680919191) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ba3b7cd84f019b49
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-778339965265553827161 : Int) * (1002774017562416016458465566292590493355680919191 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-780499093998730745707032914186069560684325982621816978027312421946751 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G027082P05AtanDown ^ 2)) * q11EdgeS005G027082P05AtanH3) = N3.frac (-780499093998730745707032914186069560684325982621816978027312421946751) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-780499093998730745707032914186069560684325982621816978027312421946751 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2121835379341499992801369641010393491551519933515369974099920898820449413 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G027082P05AtanDown ^ 2)) * q11EdgeS005G027082P05AtanH3)) = N3.frac (2121835379341499992801369641010393491551519933515369974099920898820449413) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2121835379341499992801369641010393491551519933515369974099920898820449413 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2121835379341499992801369641010393491551519933515369974099920898820449413 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G027082P05AtanDown ^ 2)) * q11EdgeS005G027082P05AtanH3)) = q11EdgeS005G027082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G027082P05AtanDown ^ 2) 2 3 q11EdgeS005G027082P05AtanH3 q11EdgeS005G027082P05AtanH2 q11EdgeS005G027082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5cfa55425f73e8a0 : q11EdgeS005G027082P05AtanH1 = N3.frac (3207369725414063519602785315221796135173613444661207148710904332689495804739867968371393888337481) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G027082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P05AtanH1_exact : hsum (-q11EdgeS005G027082P05AtanDown ^ 2) 1 5 = q11EdgeS005G027082P05AtanH1 := by
  have hBridge1 : q11EdgeS005G027082P05AtanDown = N3.frac (27898744869) (549755813888) := by simp only [q11EdgeS005G027082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27898744869 : Int) * (27898744869 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (778339965265553827161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G027082P05AtanDown * q11EdgeS005G027082P05AtanDown) = N3.frac (778339965265553827161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P05AtanDown ^ 2) = (q11EdgeS005G027082P05AtanDown * q11EdgeS005G027082P05AtanDown) := pow_two q11EdgeS005G027082P05AtanDown
  have hBridge8 : (q11EdgeS005G027082P05AtanDown ^ 2) = N3.frac (778339965265553827161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082P05AtanDown ^ 2)) = N3.frac (-778339965265553827161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (778339965265553827161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082P05AtanH1 = N3.frac (3207369725414063519602785315221796135173613444661207148710904332689495804739867968371393888337481) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5cfa55425f73e8a0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G027082P05AtanH2 = N3.frac (2121835379341499992801369641010393491551519933515369974099920898820449413) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6672f6a83b4f97fd
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-778339965265553827161 : Int) * (2121835379341499992801369641010393491551519933515369974099920898820449413 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-1651509275455886333034265857418949892703384471409227030754570108129776578307827937192145906493 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G027082P05AtanDown ^ 2)) * q11EdgeS005G027082P05AtanH2) = N3.frac (-1651509275455886333034265857418949892703384471409227030754570108129776578307827937192145906493) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-1651509275455886333034265857418949892703384471409227030754570108129776578307827937192145906493 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3207369725414063519602785315221796135173613444661207148710904332689495804739867968371393888337481 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G027082P05AtanDown ^ 2)) * q11EdgeS005G027082P05AtanH2)) = N3.frac (3207369725414063519602785315221796135173613444661207148710904332689495804739867968371393888337481) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3207369725414063519602785315221796135173613444661207148710904332689495804739867968371393888337481 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3207369725414063519602785315221796135173613444661207148710904332689495804739867968371393888337481 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G027082P05AtanDown ^ 2)) * q11EdgeS005G027082P05AtanH2)) = q11EdgeS005G027082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G027082P05AtanDown ^ 2) 1 4 q11EdgeS005G027082P05AtanH2 q11EdgeS005G027082P05AtanH1 q11EdgeS005G027082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_231ce5d4ec874797 : q11EdgeS005G027082P05AtanH0 = N3.frac (970033291332269110751869068404473470771144521187368270916113688442349823238475300105307874744001432650472517626789239093) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G027082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P05AtanH0_exact : hsum (-q11EdgeS005G027082P05AtanDown ^ 2) 0 6 = q11EdgeS005G027082P05AtanH0 := by
  have hBridge1 : q11EdgeS005G027082P05AtanDown = N3.frac (27898744869) (549755813888) := by simp only [q11EdgeS005G027082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27898744869 : Int) * (27898744869 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (778339965265553827161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G027082P05AtanDown * q11EdgeS005G027082P05AtanDown) = N3.frac (778339965265553827161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P05AtanDown ^ 2) = (q11EdgeS005G027082P05AtanDown * q11EdgeS005G027082P05AtanDown) := pow_two q11EdgeS005G027082P05AtanDown
  have hBridge8 : (q11EdgeS005G027082P05AtanDown ^ 2) = N3.frac (778339965265553827161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082P05AtanDown ^ 2)) = N3.frac (-778339965265553827161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (778339965265553827161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082P05AtanH0 = N3.frac (970033291332269110751869068404473470771144521187368270916113688442349823238475300105307874744001432650472517626789239093) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_231ce5d4ec874797
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G027082P05AtanH1 = N3.frac (3207369725414063519602785315221796135173613444661207148710904332689495804739867968371393888337481) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5cfa55425f73e8a0
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-778339965265553827161 : Int) * (3207369725414063519602785315221796135173613444661207148710904332689495804739867968371393888337481 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-832141346890857038686479663065173386020254436900334982132261038264761211215969359939645776362888739002796054370707147 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G027082P05AtanDown ^ 2)) * q11EdgeS005G027082P05AtanH1) = N3.frac (-832141346890857038686479663065173386020254436900334982132261038264761211215969359939645776362888739002796054370707147) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-832141346890857038686479663065173386020254436900334982132261038264761211215969359939645776362888739002796054370707147 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970033291332269110751869068404473470771144521187368270916113688442349823238475300105307874744001432650472517626789239093 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G027082P05AtanDown ^ 2)) * q11EdgeS005G027082P05AtanH1)) = N3.frac (970033291332269110751869068404473470771144521187368270916113688442349823238475300105307874744001432650472517626789239093) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970033291332269110751869068404473470771144521187368270916113688442349823238475300105307874744001432650472517626789239093 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970033291332269110751869068404473470771144521187368270916113688442349823238475300105307874744001432650472517626789239093 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G027082P05AtanDown ^ 2)) * q11EdgeS005G027082P05AtanH1)) = q11EdgeS005G027082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G027082P05AtanDown ^ 2) 0 5 q11EdgeS005G027082P05AtanH1 q11EdgeS005G027082P05AtanH0 q11EdgeS005G027082P05AtanH1_exact hBridge33
theorem q11EdgeS005G027082P05AtanP0_exact : (q11EdgeS005G027082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G027082P05AtanP0 := by
  have hBridge1 : q11EdgeS005G027082P05AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G027082P05AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G027082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d4dff404a68dd4ab : q11EdgeS005G027082P05AtanP1 = N3.frac (778339965265553827161) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G027082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P05AtanP1_exact : (q11EdgeS005G027082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G027082P05AtanP1 := by
  have hBridge1 : q11EdgeS005G027082P05AtanP1 = N3.frac (778339965265553827161) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d4dff404a68dd4ab
  have hBridge2 : q11EdgeS005G027082P05AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G027082P05AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082P05AtanDown = N3.frac (27898744869) (549755813888) := by simp only [q11EdgeS005G027082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27898744869 : Int) * (27898744869 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (778339965265553827161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G027082P05AtanDown * q11EdgeS005G027082P05AtanDown) = N3.frac (778339965265553827161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P05AtanDown ^ 2) = (q11EdgeS005G027082P05AtanDown * q11EdgeS005G027082P05AtanDown) := pow_two q11EdgeS005G027082P05AtanDown
  have hBridge10 : (q11EdgeS005G027082P05AtanDown ^ 2) = N3.frac (778339965265553827161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (778339965265553827161 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (778339965265553827161 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G027082P05AtanP0 * (q11EdgeS005G027082P05AtanDown ^ 2)) = N3.frac (778339965265553827161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (778339965265553827161 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (778339965265553827161 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082P05AtanP0 * (q11EdgeS005G027082P05AtanDown ^ 2)) = q11EdgeS005G027082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P05AtanDown ^ 2) 0 q11EdgeS005G027082P05AtanP0 q11EdgeS005G027082P05AtanP1 q11EdgeS005G027082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2a0b775ea1d166cf : q11EdgeS005G027082P05AtanP2 = N3.frac (605813101529583538146736413849854261319921) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G027082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P05AtanP2_exact : (q11EdgeS005G027082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G027082P05AtanP2 := by
  have hBridge1 : q11EdgeS005G027082P05AtanP2 = N3.frac (605813101529583538146736413849854261319921) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2a0b775ea1d166cf
  have hBridge2 : q11EdgeS005G027082P05AtanP1 = N3.frac (778339965265553827161) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d4dff404a68dd4ab
  have hBridge3 : q11EdgeS005G027082P05AtanDown = N3.frac (27898744869) (549755813888) := by simp only [q11EdgeS005G027082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27898744869 : Int) * (27898744869 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (778339965265553827161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G027082P05AtanDown * q11EdgeS005G027082P05AtanDown) = N3.frac (778339965265553827161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P05AtanDown ^ 2) = (q11EdgeS005G027082P05AtanDown * q11EdgeS005G027082P05AtanDown) := pow_two q11EdgeS005G027082P05AtanDown
  have hBridge10 : (q11EdgeS005G027082P05AtanDown ^ 2) = N3.frac (778339965265553827161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (778339965265553827161 : Int) * (778339965265553827161 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (605813101529583538146736413849854261319921 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G027082P05AtanP1 * (q11EdgeS005G027082P05AtanDown ^ 2)) = N3.frac (605813101529583538146736413849854261319921) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (605813101529583538146736413849854261319921 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (605813101529583538146736413849854261319921 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082P05AtanP1 * (q11EdgeS005G027082P05AtanDown ^ 2)) = q11EdgeS005G027082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P05AtanDown ^ 2) 1 q11EdgeS005G027082P05AtanP1 q11EdgeS005G027082P05AtanP2 q11EdgeS005G027082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_06a55bd1864e7d48 : q11EdgeS005G027082P05AtanP3 = N3.frac (471528548401953485201163356837450372910557330058354628960174281) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G027082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P05AtanP3_exact : (q11EdgeS005G027082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G027082P05AtanP3 := by
  have hBridge1 : q11EdgeS005G027082P05AtanP3 = N3.frac (471528548401953485201163356837450372910557330058354628960174281) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_06a55bd1864e7d48
  have hBridge2 : q11EdgeS005G027082P05AtanP2 = N3.frac (605813101529583538146736413849854261319921) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2a0b775ea1d166cf
  have hBridge3 : q11EdgeS005G027082P05AtanDown = N3.frac (27898744869) (549755813888) := by simp only [q11EdgeS005G027082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27898744869 : Int) * (27898744869 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (778339965265553827161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G027082P05AtanDown * q11EdgeS005G027082P05AtanDown) = N3.frac (778339965265553827161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P05AtanDown ^ 2) = (q11EdgeS005G027082P05AtanDown * q11EdgeS005G027082P05AtanDown) := pow_two q11EdgeS005G027082P05AtanDown
  have hBridge10 : (q11EdgeS005G027082P05AtanDown ^ 2) = N3.frac (778339965265553827161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (605813101529583538146736413849854261319921 : Int) * (778339965265553827161 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (471528548401953485201163356837450372910557330058354628960174281 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G027082P05AtanP2 * (q11EdgeS005G027082P05AtanDown ^ 2)) = N3.frac (471528548401953485201163356837450372910557330058354628960174281) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (471528548401953485201163356837450372910557330058354628960174281 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (471528548401953485201163356837450372910557330058354628960174281 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082P05AtanP2 * (q11EdgeS005G027082P05AtanDown ^ 2)) = q11EdgeS005G027082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P05AtanDown ^ 2) 2 q11EdgeS005G027082P05AtanP2 q11EdgeS005G027082P05AtanP3 q11EdgeS005G027082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a051c3d2fcd231eb : q11EdgeS005G027082P05AtanP4 = N3.frac (367009513984893492246911083684014939318179004307918327600947971450374571169111446241) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G027082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P05AtanP4_exact : (q11EdgeS005G027082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G027082P05AtanP4 := by
  have hBridge1 : q11EdgeS005G027082P05AtanP4 = N3.frac (367009513984893492246911083684014939318179004307918327600947971450374571169111446241) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a051c3d2fcd231eb
  have hBridge2 : q11EdgeS005G027082P05AtanP3 = N3.frac (471528548401953485201163356837450372910557330058354628960174281) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_06a55bd1864e7d48
  have hBridge3 : q11EdgeS005G027082P05AtanDown = N3.frac (27898744869) (549755813888) := by simp only [q11EdgeS005G027082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27898744869 : Int) * (27898744869 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (778339965265553827161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G027082P05AtanDown * q11EdgeS005G027082P05AtanDown) = N3.frac (778339965265553827161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P05AtanDown ^ 2) = (q11EdgeS005G027082P05AtanDown * q11EdgeS005G027082P05AtanDown) := pow_two q11EdgeS005G027082P05AtanDown
  have hBridge10 : (q11EdgeS005G027082P05AtanDown ^ 2) = N3.frac (778339965265553827161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (471528548401953485201163356837450372910557330058354628960174281 : Int) * (778339965265553827161 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (367009513984893492246911083684014939318179004307918327600947971450374571169111446241 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G027082P05AtanP3 * (q11EdgeS005G027082P05AtanDown ^ 2)) = N3.frac (367009513984893492246911083684014939318179004307918327600947971450374571169111446241) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (367009513984893492246911083684014939318179004307918327600947971450374571169111446241 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (367009513984893492246911083684014939318179004307918327600947971450374571169111446241 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082P05AtanP3 * (q11EdgeS005G027082P05AtanDown ^ 2)) = q11EdgeS005G027082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P05AtanDown ^ 2) 3 q11EdgeS005G027082P05AtanP3 q11EdgeS005G027082P05AtanP4 q11EdgeS005G027082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_cbc609d8a8d6efdf : q11EdgeS005G027082P05AtanP5 = N3.frac (285658172367129792327375563037858178381148680411001610823024396056951856350942543509271036262029257151801) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G027082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P05AtanP5_exact : (q11EdgeS005G027082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G027082P05AtanP5 := by
  have hBridge1 : q11EdgeS005G027082P05AtanP5 = N3.frac (285658172367129792327375563037858178381148680411001610823024396056951856350942543509271036262029257151801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_cbc609d8a8d6efdf
  have hBridge2 : q11EdgeS005G027082P05AtanP4 = N3.frac (367009513984893492246911083684014939318179004307918327600947971450374571169111446241) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a051c3d2fcd231eb
  have hBridge3 : q11EdgeS005G027082P05AtanDown = N3.frac (27898744869) (549755813888) := by simp only [q11EdgeS005G027082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27898744869 : Int) * (27898744869 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (778339965265553827161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G027082P05AtanDown * q11EdgeS005G027082P05AtanDown) = N3.frac (778339965265553827161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P05AtanDown ^ 2) = (q11EdgeS005G027082P05AtanDown * q11EdgeS005G027082P05AtanDown) := pow_two q11EdgeS005G027082P05AtanDown
  have hBridge10 : (q11EdgeS005G027082P05AtanDown ^ 2) = N3.frac (778339965265553827161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (367009513984893492246911083684014939318179004307918327600947971450374571169111446241 : Int) * (778339965265553827161 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (285658172367129792327375563037858178381148680411001610823024396056951856350942543509271036262029257151801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G027082P05AtanP4 * (q11EdgeS005G027082P05AtanDown ^ 2)) = N3.frac (285658172367129792327375563037858178381148680411001610823024396056951856350942543509271036262029257151801) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (285658172367129792327375563037858178381148680411001610823024396056951856350942543509271036262029257151801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (285658172367129792327375563037858178381148680411001610823024396056951856350942543509271036262029257151801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082P05AtanP4 * (q11EdgeS005G027082P05AtanDown ^ 2)) = q11EdgeS005G027082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P05AtanDown ^ 2) 4 q11EdgeS005G027082P05AtanP4 q11EdgeS005G027082P05AtanP5 q11EdgeS005G027082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8ae5e6961b45d94d : q11EdgeS005G027082P05AtanP6 = N3.frac (222339171958053390642454695386099542431837471372353042841442777824504053308671850205933291898204266005139070887779585893866961) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G027082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P05AtanP6_exact : (q11EdgeS005G027082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G027082P05AtanP6 := by
  have hBridge1 : q11EdgeS005G027082P05AtanP6 = N3.frac (222339171958053390642454695386099542431837471372353042841442777824504053308671850205933291898204266005139070887779585893866961) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8ae5e6961b45d94d
  have hBridge2 : q11EdgeS005G027082P05AtanP5 = N3.frac (285658172367129792327375563037858178381148680411001610823024396056951856350942543509271036262029257151801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_cbc609d8a8d6efdf
  have hBridge3 : q11EdgeS005G027082P05AtanDown = N3.frac (27898744869) (549755813888) := by simp only [q11EdgeS005G027082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27898744869 : Int) * (27898744869 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (778339965265553827161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G027082P05AtanDown * q11EdgeS005G027082P05AtanDown) = N3.frac (778339965265553827161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P05AtanDown ^ 2) = (q11EdgeS005G027082P05AtanDown * q11EdgeS005G027082P05AtanDown) := pow_two q11EdgeS005G027082P05AtanDown
  have hBridge10 : (q11EdgeS005G027082P05AtanDown ^ 2) = N3.frac (778339965265553827161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (285658172367129792327375563037858178381148680411001610823024396056951856350942543509271036262029257151801 : Int) * (778339965265553827161 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (222339171958053390642454695386099542431837471372353042841442777824504053308671850205933291898204266005139070887779585893866961 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G027082P05AtanP5 * (q11EdgeS005G027082P05AtanDown ^ 2)) = N3.frac (222339171958053390642454695386099542431837471372353042841442777824504053308671850205933291898204266005139070887779585893866961) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (222339171958053390642454695386099542431837471372353042841442777824504053308671850205933291898204266005139070887779585893866961 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (222339171958053390642454695386099542431837471372353042841442777824504053308671850205933291898204266005139070887779585893866961 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082P05AtanP5 * (q11EdgeS005G027082P05AtanDown ^ 2)) = q11EdgeS005G027082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P05AtanDown ^ 2) 5 q11EdgeS005G027082P05AtanP5 q11EdgeS005G027082P05AtanP6 q11EdgeS005G027082P05AtanP5_exact hBridge19
def q11EdgeS005G027082P05AtanSeries : QI := ⟨((106329633964476399168001726160762188019928337623081609371297487425943469827400483203053062864519183616247533937404926846593058089257670668970229660138262859 : Rat) / (5005 * 2 ^ 507)), ((106329633966383673413822170652338019911242588940509144163940756897297732475322254712677349283054183780387481327075098880621509831787595204798194290444021429 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS005G027082P05AtanShifted : QI := ⟨((138835264236442844704005502976753149013191246000429827886843472718176961635295190916547040649373290120861632321231329256784051628632084126710061087976854415045750676832603 : Rat) / (477313995361328125 * 2 ^ 507)), ((138835264236624736550463700518049003221080755312563919065119471695049528971821713294675225308745971821661609198598142847145226764039475161763248417606687120372373104574117 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS005G027082P05AtanPositive : QI := ⟨((175310962142234000021435288032642707620518539581261039673592853699273077828643532644569104494041128757313499660964751771049071405716005732972859600766453940601543449952603 : Rat) / (477313995361328125 * 2 ^ 507)), ((175310962142415891868893444069575780459964202118042477882926243633204088724213260180004488228792557781550412989264863109612162303700205737471916825965876269477476746870437 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS005G027082P05AtanValue : QI := ⟨((-240955552397 : Rat) / 274877906944), ((-481911104793 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_11627ca46c19e441 : q11EdgeS005G027082P05AtanSeries.lo = N3.frac (106329633964476399168001726160762188019928337623081609371297487425943469827400483203053062864519183616247533937404926846593058089257670668970229660138262859) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G027082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c1525db5438e8d37 : q11EdgeS005G027082P05AtanSeries.hi = N3.frac (106329633966383673413822170652338019911242588940509144163940756897297732475322254712677349283054183780387481327075098880621509831787595204798194290444021429) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G027082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P05AtanSeries_exact : atser q11EdgeS005G027082P05AtanRatio = q11EdgeS005G027082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G027082P05AtanRatio q11EdgeS005G027082P05AtanDown q11EdgeS005G027082P05AtanUp q11EdgeS005G027082P05AtanH0 q11EdgeS005G027082P05AtanP6 q11EdgeS005G027082P05AtanSeries
    q11EdgeS005G027082P05AtanDown_exact q11EdgeS005G027082P05AtanUp_exact q11EdgeS005G027082P05AtanH0_exact q11EdgeS005G027082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G027082P05AtanDown = N3.frac (27898744869) (549755813888) := by simp only [q11EdgeS005G027082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G027082P05AtanUp = N3.frac (55797489739) (1099511627776) := by simp only [q11EdgeS005G027082P05AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G027082P05AtanH0 = N3.frac (970033291332269110751869068404473470771144521187368270916113688442349823238475300105307874744001432650472517626789239093) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_231ce5d4ec874797
  have hBridge7 : q11EdgeS005G027082P05AtanP6 = N3.frac (222339171958053390642454695386099542431837471372353042841442777824504053308671850205933291898204266005139070887779585893866961) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8ae5e6961b45d94d
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 549755813888 ≤ (27898744869 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G027082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (27898744869 : Int) * (970033291332269110751869068404473470771144521187368270916113688442349823238475300105307874744001432650472517626789239093 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (27062711309315325027715899904309114259323089683733552335834328694851671733377469742196193230179504657686019221565898341090247963817 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G027082P05AtanDown * q11EdgeS005G027082P05AtanH0) = N3.frac (27062711309315325027715899904309114259323089683733552335834328694851671733377469742196193230179504657686019221565898341090247963817) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (27898744869 : Int) * (222339171958053390642454695386099542431837471372353042841442777824504053308671850205933291898204266005139070887779585893866961 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (6202983832842450715414235546467902583343473436691368842429238878388489439715011254137518020701305536524784781561867996759465656767373109 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G027082P05AtanDown * q11EdgeS005G027082P05AtanP6) = N3.frac (6202983832842450715414235546467902583343473436691368842429238878388489439715011254137518020701305536524784781561867996759465656767373109) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (6202983832842450715414235546467902583343473436691368842429238878388489439715011254137518020701305536524784781561867996759465656767373109 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (6202983832842450715414235546467902583343473436691368842429238878388489439715011254137518020701305536524784781561867996759465656767373109 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G027082P05AtanDown * q11EdgeS005G027082P05AtanP6) / (13 : Rat)) = N3.frac (6202983832842450715414235546467902583343473436691368842429238878388489439715011254137518020701305536524784781561867996759465656767373109) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((27062711309315325027715899904309114259323089683733552335834328694851671733377469742196193230179504657686019221565898341090247963817 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (6202983832842450715414235546467902583343473436691368842429238878388489439715011254137518020701305536524784781561867996759465656767373109 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (106329633964476399168001726160762188019928337623081609371297487425943469827400483203053062864519183616247533937404926846593058089257670668970229660138262859 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G027082P05AtanDown * q11EdgeS005G027082P05AtanH0) - ((q11EdgeS005G027082P05AtanDown * q11EdgeS005G027082P05AtanP6) / (13 : Rat))) = N3.frac (106329633964476399168001726160762188019928337623081609371297487425943469827400483203053062864519183616247533937404926846593058089257670668970229660138262859) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((27062711309315325027715899904309114259323089683733552335834328694851671733377469742196193230179504657686019221565898341090247963817 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (6202983832842450715414235546467902583343473436691368842429238878388489439715011254137518020701305536524784781561867996759465656767373109 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (106329633964476403944299277449449238888889708403366598545772033678297478497914419562189931445077849302136409877410189970677339891896028173758785371015556789 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G027082P05AtanDown * q11EdgeS005G027082P05AtanH0) + ((q11EdgeS005G027082P05AtanDown * q11EdgeS005G027082P05AtanP6) / (13 : Rat))) = N3.frac (106329633964476403944299277449449238888889708403366598545772033678297478497914419562189931445077849302136409877410189970677339891896028173758785371015556789) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((55797489739 : Int) * 549755813888 - (27898744869 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge43 : (q11EdgeS005G027082P05AtanUp - q11EdgeS005G027082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((106329633964476403944299277449449238888889708403366598545772033678297478497914419562189931445077849302136409877410189970677339891896028173758785371015556789 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (106329633966383673413822170652338019911242588940509144163940756897297732475322254712677349283054183780387481327075098880621509831787595204798194290444021429 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G027082P05AtanDown * q11EdgeS005G027082P05AtanH0) + ((q11EdgeS005G027082P05AtanDown * q11EdgeS005G027082P05AtanP6) / (13 : Rat))) + (q11EdgeS005G027082P05AtanUp - q11EdgeS005G027082P05AtanDown)) = N3.frac (106329633966383673413822170652338019911242588940509144163940756897297732475322254712677349283054183780387481327075098880621509831787595204798194290444021429) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G027082P05AtanSeries.lo = N3.frac (106329633964476399168001726160762188019928337623081609371297487425943469827400483203053062864519183616247533937404926846593058089257670668970229660138262859) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_11627ca46c19e441
  have hBridge52 : q11EdgeS005G027082P05AtanSeries.hi = N3.frac (106329633966383673413822170652338019911242588940509144163940756897297732475322254712677349283054183780387481327075098880621509831787595204798194290444021429) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c1525db5438e8d37
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (106329633964476399168001726160762188019928337623081609371297487425943469827400483203053062864519183616247533937404926846593058089257670668970229660138262859 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (106329633964476399168001726160762188019928337623081609371297487425943469827400483203053062864519183616247533937404926846593058089257670668970229660138262859 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G027082P05AtanDown * q11EdgeS005G027082P05AtanH0) - ((q11EdgeS005G027082P05AtanDown * q11EdgeS005G027082P05AtanP6) / (13 : Rat))) = q11EdgeS005G027082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (106329633966383673413822170652338019911242588940509144163940756897297732475322254712677349283054183780387481327075098880621509831787595204798194290444021429 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (106329633966383673413822170652338019911242588940509144163940756897297732475322254712677349283054183780387481327075098880621509831787595204798194290444021429 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G027082P05AtanDown * q11EdgeS005G027082P05AtanH0) + ((q11EdgeS005G027082P05AtanDown * q11EdgeS005G027082P05AtanP6) / (13 : Rat))) + (q11EdgeS005G027082P05AtanUp - q11EdgeS005G027082P05AtanDown)) = q11EdgeS005G027082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_7de338808a0131df : q11EdgeS005G027082P05AtanShifted.lo = N3.frac (138835264236442844704005502976753149013191246000429827886843472718176961635295190916547040649373290120861632321231329256784051628632084126710061087976854415045750676832603) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G027082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_91152b217cd92805 : q11EdgeS005G027082P05AtanShifted.hi = N3.frac (138835264236624736550463700518049003221080755312563919065119471695049528971821713294675225308745971821661609198598142847145226764039475161763248417606687120372373104574117) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G027082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P05AtanShifted_exact : atanS q11EdgeS005G027082P05AtanReduced = q11EdgeS005G027082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G027082P05AtanReduced q11EdgeS005G027082P05AtanRatio q11EdgeS005G027082P05AtanIndex q11EdgeS005G027082P05AtanSeries q11EdgeS005G027082P05AtanShifted
    q11EdgeS005G027082P05AtanIndex_exact q11EdgeS005G027082P05AtanRatio_exact q11EdgeS005G027082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G027082P05AtanSeries.lo = N3.frac (106329633964476399168001726160762188019928337623081609371297487425943469827400483203053062864519183616247533937404926846593058089257670668970229660138262859) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_11627ca46c19e441
  have hBridge9 : q11EdgeS005G027082P05AtanSeries.hi = N3.frac (106329633966383673413822170652338019911242588940509144163940756897297732475322254712677349283054183780387481327075098880621509831787595204798194290444021429) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c1525db5438e8d37
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((643501108793284386802 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (106329633964476399168001726160762188019928337623081609371297487425943469827400483203053062864519183616247533937404926846593058089257670668970229660138262859 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (138835264236442844704005502976753149013191246000429827886843472718176961635295190916547040649373290120861632321231329256784051628632084126710061087976854415045750676832603 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G027082P05AtanSeries.lo) = N3.frac (138835264236442844704005502976753149013191246000429827886843472718176961635295190916547040649373290120861632321231329256784051628632084126710061087976854415045750676832603) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((643501108793284386803 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (106329633966383673413822170652338019911242588940509144163940756897297732475322254712677349283054183780387481327075098880621509831787595204798194290444021429 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (138835264236624736550463700518049003221080755312563919065119471695049528971821713294675225308745971821661609198598142847145226764039475161763248417606687120372373104574117 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G027082P05AtanSeries.hi) = N3.frac (138835264236624736550463700518049003221080755312563919065119471695049528971821713294675225308745971821661609198598142847145226764039475161763248417606687120372373104574117) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G027082P05AtanShifted.lo = N3.frac (138835264236442844704005502976753149013191246000429827886843472718176961635295190916547040649373290120861632321231329256784051628632084126710061087976854415045750676832603) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7de338808a0131df
  have hBridge21 : q11EdgeS005G027082P05AtanShifted.hi = N3.frac (138835264236624736550463700518049003221080755312563919065119471695049528971821713294675225308745971821661609198598142847145226764039475161763248417606687120372373104574117) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_91152b217cd92805
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (138835264236442844704005502976753149013191246000429827886843472718176961635295190916547040649373290120861632321231329256784051628632084126710061087976854415045750676832603 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (138835264236442844704005502976753149013191246000429827886843472718176961635295190916547040649373290120861632321231329256784051628632084126710061087976854415045750676832603 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G027082P05AtanSeries.lo) = q11EdgeS005G027082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (138835264236624736550463700518049003221080755312563919065119471695049528971821713294675225308745971821661609198598142847145226764039475161763248417606687120372373104574117 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (138835264236624736550463700518049003221080755312563919065119471695049528971821713294675225308745971821661609198598142847145226764039475161763248417606687120372373104574117 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G027082P05AtanSeries.hi) = q11EdgeS005G027082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G027082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_5dbe04ef6e6823d4 : q11EdgeS005G027082P05AtanPositive.lo = N3.frac (175310962142234000021435288032642707620518539581261039673592853699273077828643532644569104494041128757313499660964751771049071405716005732972859600766453940601543449952603) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G027082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fb248330f7683da2 : q11EdgeS005G027082P05AtanPositive.hi = N3.frac (175310962142415891868893444069575780459964202118042477882926243633204088724213260180004488228792557781550412989264863109612162303700205737471916825965876269477476746870437) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G027082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P05AtanPositive_exact : atanP q11EdgeS005G027082P05AtanMagnitude = q11EdgeS005G027082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G027082P05AtanMagnitude q11EdgeS005G027082P05AtanReduced q11EdgeS005G027082P05AtanShifted q11EdgeS005G027082P05AtanPositive
    q11EdgeS005G027082P05AtanReduced_exact q11EdgeS005G027082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G027082P05AtanMagnitude = N3.frac (5427307618750899659507) (4517855603037500000000) := by simp only [q11EdgeS005G027082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (4517855603037500000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 4517855603037500000000 < (5427307618750899659507 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G027082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G027082P05AtanShifted.lo = N3.frac (138835264236442844704005502976753149013191246000429827886843472718176961635295190916547040649373290120861632321231329256784051628632084126710061087976854415045750676832603) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7de338808a0131df
  have hBridge24 : q11EdgeS005G027082P05AtanShifted.hi = N3.frac (138835264236624736550463700518049003221080755312563919065119471695049528971821713294675225308745971821661609198598142847145226764039475161763248417606687120372373104574117) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_91152b217cd92805
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (138835264236624736550463700518049003221080755312563919065119471695049528971821713294675225308745971821661609198598142847145226764039475161763248417606687120372373104574117 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (175310962142234000021435288032642707620518539581261039673592853699273077828643532644569104494041128757313499660964751771049071405716005732972859600766453940601543449952603 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G027082P05AtanShifted.hi) = N3.frac (175310962142234000021435288032642707620518539581261039673592853699273077828643532644569104494041128757313499660964751771049071405716005732972859600766453940601543449952603) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (138835264236442844704005502976753149013191246000429827886843472718176961635295190916547040649373290120861632321231329256784051628632084126710061087976854415045750676832603 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (175310962142415891868893444069575780459964202118042477882926243633204088724213260180004488228792557781550412989264863109612162303700205737471916825965876269477476746870437 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G027082P05AtanShifted.lo) = N3.frac (175310962142415891868893444069575780459964202118042477882926243633204088724213260180004488228792557781550412989264863109612162303700205737471916825965876269477476746870437) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G027082P05AtanPositive.lo = N3.frac (175310962142234000021435288032642707620518539581261039673592853699273077828643532644569104494041128757313499660964751771049071405716005732972859600766453940601543449952603) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5dbe04ef6e6823d4
  have hBridge46 : q11EdgeS005G027082P05AtanPositive.hi = N3.frac (175310962142415891868893444069575780459964202118042477882926243633204088724213260180004488228792557781550412989264863109612162303700205737471916825965876269477476746870437) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fb248330f7683da2
  have hInt47 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (175310962142234000021435288032642707620518539581261039673592853699273077828643532644569104494041128757313499660964751771049071405716005732972859600766453940601543449952603 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (175310962142234000021435288032642707620518539581261039673592853699273077828643532644569104494041128757313499660964751771049071405716005732972859600766453940601543449952603 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G027082P05AtanShifted.hi) = q11EdgeS005G027082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (175310962142415891868893444069575780459964202118042477882926243633204088724213260180004488228792557781550412989264863109612162303700205737471916825965876269477476746870437 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (175310962142415891868893444069575780459964202118042477882926243633204088724213260180004488228792557781550412989264863109612162303700205737471916825965876269477476746870437 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G027082P05AtanShifted.lo) = q11EdgeS005G027082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G027082P05AtanValue_exact : atanI q11EdgeS005G027082P05AtanArgument = q11EdgeS005G027082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G027082P05AtanArgument q11EdgeS005G027082P05AtanMagnitude q11EdgeS005G027082P05AtanPositive q11EdgeS005G027082P05AtanValue
    q11EdgeS005G027082P05AtanMagnitude_exact q11EdgeS005G027082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G027082P05AtanArgument = N3.frac (-5427307618750899659507) (4517855603037500000000) := by simp only [q11EdgeS005G027082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (4517855603037500000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-5427307618750899659507 : Int) * 1 < (0 : Int) * 4517855603037500000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G027082P05AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G027082P05AtanPositive.lo = N3.frac (175310962142234000021435288032642707620518539581261039673592853699273077828643532644569104494041128757313499660964751771049071405716005732972859600766453940601543449952603) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5dbe04ef6e6823d4
  have hBridge10 : q11EdgeS005G027082P05AtanPositive.hi = N3.frac (175310962142415891868893444069575780459964202118042477882926243633204088724213260180004488228792557781550412989264863109612162303700205737471916825965876269477476746870437) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fb248330f7683da2
  have hBridge11 : (-q11EdgeS005G027082P05AtanPositive.hi) = N3.frac (-175310962142415891868893444069575780459964202118042477882926243633204088724213260180004488228792557781550412989264863109612162303700205737471916825965876269477476746870437) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (175310962142415891868893444069575780459964202118042477882926243633204088724213260180004488228792557781550412989264863109612162303700205737471916825965876269477476746870437) (((477313995361328125 * 2 ^ 507 : Nat) : Int)))
  have hInt12 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : (-963822209588 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) ≤ (-175310962142415891868893444069575780459964202118042477882926243633204088724213260180004488228792557781550412989264863109612162303700205737471916825965876269477476746870437 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 86894301480819306585391339872388584589867430073034279390963510608513804625260082988419777668030845453540648247618855142017279224942412440484872827841117079296700357541888 rfl
  have hInt14 : (-175310962142415891868893444069575780459964202118042477882926243633204088724213260180004488228792557781550412989264863109612162303700205737471916825965876269477476746870437 : Int) * 1099511627776 < ((-963822209588 : Int)+1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 113097397646624419725839305057080821621610761338654432417677520852926010450489381698967512518628704186842504267742938747156699888975512269377301007422882920703299642458111 rfl
  have hBridge15 : (rdn (-q11EdgeS005G027082P05AtanPositive.hi)) = N3.frac (-963822209588) 1099511627776 := root129_rdn_cert (-963822209588 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G027082P05AtanPositive.lo) = N3.frac (-175310962142234000021435288032642707620518539581261039673592853699273077828643532644569104494041128757313499660964751771049071405716005732972859600766453940601543449952603) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (175310962142234000021435288032642707620518539581261039673592853699273077828643532644569104494041128757313499660964751771049071405716005732972859600766453940601543449952603) (((477313995361328125 * 2 ^ 507 : Nat) : Int)))
  have hInt17 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((-963822209586 : Int)-1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) < (-175310962142234000021435288032642707620518539581261039673592853699273077828643532644569104494041128757313499660964751771049071405716005732972859600766453940601543449952603 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 86894803631276612489844787411393895697729836147863769706941363420136658944878109364770432662231225678242800637795375369300604186929420867013350029835344724622685421699071 rfl
  have hInt19 : (-175310962142234000021435288032642707620518539581261039673592853699273077828643532644569104494041128757313499660964751771049071405716005732972859600766453940601543449952603 : Int) * 1099511627776 ≤ (-963822209586 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 113096895496167113821385857518075510513748355263824942101699668041303156130871355322616857524428323962140351877566418519873374926988503842848823805428655275377314578300928 rfl
  have hBridge20 : (rup (-q11EdgeS005G027082P05AtanPositive.lo)) = N3.frac (-963822209586) 1099511627776 := root129_rup_cert (-963822209586 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G027082P05AtanValue.lo = N3.frac (-240955552397) (274877906944) := by simp only [q11EdgeS005G027082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G027082P05AtanValue.hi = N3.frac (-481911104793) (549755813888) := by simp only [q11EdgeS005G027082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-963822209588 : Int) * 274877906944 = (-240955552397 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G027082P05AtanPositive.hi)) = q11EdgeS005G027082P05AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-963822209586 : Int) * 549755813888 = (-481911104793 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G027082P05AtanPositive.lo)) = q11EdgeS005G027082P05AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G027082P05 : EV := ⟨⟨((104602711881 : Rat) / 549755813888), ((209205423765 : Rat) / 1099511627776)⟩, ⟨((66109455545 : Rat) / 2199023255552), ((66109455547 : Rat) / 2199023255552)⟩, ⟨((-240955552397 : Rat) / 274877906944), ((-481911104793 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G027082P05AtU_exact : edge q11EdgeS005G027082P05U q11EdgeS005G027082Y = q11EdgeS005G027082P05 := by
  refine q11Edge082_exact q11EdgeS005G027082P05U q11EdgeS005G027082Y q11EdgeS005G027082P05LogArgument q11EdgeS005G027082P05AtanArgument q11EdgeS005G027082P05LogValue q11EdgeS005G027082P05AtanValue q11EdgeS005G027082P05
    q11EdgeS005G027082P05LogArgument_exact q11EdgeS005G027082P05AtanArgument_exact q11EdgeS005G027082P05LogValue_exact q11EdgeS005G027082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G027082P05U = N3.frac (-5427307618750899659507) (6852499628122219722500) := by simp only [q11EdgeS005G027082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G027082Y = N3.frac (1807142241215000000) (2740999851248887889) := by simp only [q11EdgeS005G027082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (6852499628122219722500 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-5427307618750899659507 : Int) * 1 < (0 : Int) * 6852499628122219722500 := by decide +kernel
  have hBridge19 : q11EdgeS005G027082P05U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (2740999851248887889 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 2740999851248887889 ≤ (1807142241215000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G027082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G027082P05LogValue.lo = N3.frac (66109455545) (1099511627776) := by simp only [q11EdgeS005G027082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G027082P05LogValue.hi = N3.frac (66109455547) (1099511627776) := by simp only [q11EdgeS005G027082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (66109455545 : Int) * (2199023255552 : Int) = (66109455545 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P05LogValue.lo) = N3.frac (66109455545) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (66109455547 : Int) * (2199023255552 : Int) = (66109455547 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P05LogValue.hi) = N3.frac (66109455547) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G027082P05AtanValue.lo = N3.frac (-240955552397) (274877906944) := by simp only [q11EdgeS005G027082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G027082P05AtanValue.hi = N3.frac (-481911104793) (549755813888) := by simp only [q11EdgeS005G027082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((66109455547 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2132913800005 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P05LogValue.hi) - (1 : Rat)) = N3.frac (-2132913800005) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (6852499628122219722500 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (3013761208180438589344122404864000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-5427307618750899659507 : Int) * (-2132913800005 : Int) * (3013761208180438589344122404864000 : Int) = (2315195863381213836854307198979507 : Int) * 6852499628122219722500 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G027082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P05LogValue.hi) - (1 : Rat))) = N3.frac (2315195863381213836854307198979507) (3013761208180438589344122404864000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (11772504719454838239625478144 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (1807142241215000000 : Int) * (-240955552397 : Int) * (11772504719454838239625478144 : Int) = (-6803764952998639772536796875 : Int) * 2740999851248887889 * 274877906944 := by decide +kernel
  have hBridge52 : (q11EdgeS005G027082Y * q11EdgeS005G027082P05AtanValue.lo) = N3.frac (-6803764952998639772536796875) (11772504719454838239625478144) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (3013761208180438589344122404864000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (11772504719454838239625478144 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (3013761208180438589344122404864000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((2315195863381213836854307198979507 : Int) * 11772504719454838239625478144 + (-6803764952998639772536796875 : Int) * 3013761208180438589344122404864000) * (3013761208180438589344122404864000 : Int) = (573432035413562055084887198979507 : Int) * 3013761208180438589344122404864000 * 11772504719454838239625478144 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G027082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G027082Y * q11EdgeS005G027082P05AtanValue.lo)) = N3.frac (573432035413562055084887198979507) (3013761208180438589344122404864000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((66109455545 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2132913800007 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P05LogValue.lo) - (1 : Rat)) = N3.frac (-2132913800007) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (6852499628122219722500 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (15068806040902192946720612024320000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-5427307618750899659507 : Int) * (-2132913800007 : Int) * (15068806040902192946720612024320000 : Int) = (11575979316916923799509037794216549 : Int) * 6852499628122219722500 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G027082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P05LogValue.lo) - (1 : Rat))) = N3.frac (11575979316916923799509037794216549) (15068806040902192946720612024320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (23545009438909676479250956288 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (1807142241215000000 : Int) * (-481911104793 : Int) * (23545009438909676479250956288 : Int) = (-13607529905969042947554609375 : Int) * 2740999851248887889 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G027082Y * q11EdgeS005G027082P05AtanValue.hi) = N3.frac (-13607529905969042947554609375) (23545009438909676479250956288) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (15068806040902192946720612024320000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (23545009438909676479250956288 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (15068806040902192946720612024320000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((11575979316916923799509037794216549 : Int) * 23545009438909676479250956288 + (-13607529905969042947554609375 : Int) * 15068806040902192946720612024320000) * (15068806040902192946720612024320000 : Int) = (2867160177096736313074087794216549 : Int) * 15068806040902192946720612024320000 * 23545009438909676479250956288 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G027082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G027082Y * q11EdgeS005G027082P05AtanValue.hi)) = N3.frac (2867160177096736313074087794216549) (15068806040902192946720612024320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (3013761208180438589344122404864000 : Nat) := by decide +kernel
  have hInt79 : (209205423762 : Int) * 3013761208180438589344122404864000 ≤ (573432035413562055084887198979507 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (573432035413562055084887198979507 : Int) * 1099511627776 < ((209205423762 : Int)+1) * 3013761208180438589344122404864000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G027082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G027082Y * q11EdgeS005G027082P05AtanValue.lo))) = N3.frac (209205423762) 1099511627776 := root129_rdn_cert (209205423762 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (15068806040902192946720612024320000 : Nat) := by decide +kernel
  have hInt83 : ((209205423765 : Int)-1) * 15068806040902192946720612024320000 < (2867160177096736313074087794216549 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (2867160177096736313074087794216549 : Int) * 1099511627776 ≤ (209205423765 : Int) * 15068806040902192946720612024320000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G027082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G027082Y * q11EdgeS005G027082P05AtanValue.hi))) = N3.frac (209205423765) 1099511627776 := root129_rup_cert (209205423765 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G027082P05.g.lo = N3.frac (104602711881) (549755813888) := by simp only [q11EdgeS005G027082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (209205423762 : Int) * 549755813888 = (104602711881 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G027082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G027082Y * q11EdgeS005G027082P05AtanValue.lo))) = q11EdgeS005G027082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G027082P05.g.hi = N3.frac (209205423765) (1099511627776) := by simp only [q11EdgeS005G027082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (209205423765 : Int) * 1099511627776 = (209205423765 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G027082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G027082Y * q11EdgeS005G027082P05AtanValue.hi))) = q11EdgeS005G027082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G027082P05.l.lo = N3.frac (66109455545) (2199023255552) := by simp only [q11EdgeS005G027082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (66109455545 : Int) * 2199023255552 = (66109455545 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P05LogValue.lo) = q11EdgeS005G027082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G027082P05.l.hi = N3.frac (66109455547) (2199023255552) := by simp only [q11EdgeS005G027082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (66109455547 : Int) * 2199023255552 = (66109455547 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P05LogValue.hi) = q11EdgeS005G027082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G027082P05.a.lo = N3.frac (-240955552397) (274877906944) := by simp only [q11EdgeS005G027082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-240955552397 : Int) * 274877906944 = (-240955552397 : Int) * 274877906944 := by decide +kernel
  have hBridge110 : q11EdgeS005G027082P05AtanValue.lo = q11EdgeS005G027082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G027082P05.a.hi = N3.frac (-481911104793) (549755813888) := by simp only [q11EdgeS005G027082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-481911104793 : Int) * 549755813888 = (-481911104793 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G027082P05AtanValue.hi = q11EdgeS005G027082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G027082P05_exact : edge (q11EdgeS005G027082X - pinnedEdge 5) q11EdgeS005G027082Y = q11EdgeS005G027082P05 := by
  rw [q11EdgeS005G027082P05U_exact]
  exact q11EdgeS005G027082P05AtU_exact

end Li2Lean.P0.Q11Data
end
