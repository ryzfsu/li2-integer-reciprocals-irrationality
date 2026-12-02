/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G029.Coordinates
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

def q11EdgeS005G029082P04U : Rat := ((-1412738044789280989 : Rat) / 1924364635402445000)
def q11EdgeS005G029082P04LogArgument : Rat := ((3175334793759285725817955511596818121 : Rat) / 3703179249987585076227111978025000000)
def q11EdgeS005G029082P04AtanArgument : Rat := ((-1412738044789280989 : Rat) / 1086050648250000000)
theorem q11EdgeS005G029082P04U_exact : q11EdgeS005G029082X - pinnedEdge 4 = q11EdgeS005G029082P04U := by
  have hBridge1 : q11EdgeS005G029082X = N3.frac (30535431762552761) (1924364635402445000) := by simp only [q11EdgeS005G029082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((30535431762552761 : Int) * 32 - (24 : Int) * 1924364635402445000) * (1924364635402445000 : Int) = (-1412738044789280989 : Int) * 1924364635402445000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G029082X - pinnedEdge 4) = N3.frac (-1412738044789280989) (1924364635402445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G029082P04U = N3.frac (-1412738044789280989) (1924364635402445000) := by simp only [q11EdgeS005G029082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-1412738044789280989 : Int) * 1924364635402445000 = (-1412738044789280989 : Int) * 1924364635402445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G029082X - pinnedEdge 4) = q11EdgeS005G029082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G029082P04LogArgument_exact : q11EdgeS005G029082P04U ^ 2 + q11EdgeS005G029082Y ^ 2 = q11EdgeS005G029082P04LogArgument := by
  have hBridge1 : q11EdgeS005G029082P04U = N3.frac (-1412738044789280989) (1924364635402445000) := by simp only [q11EdgeS005G029082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3703179249987585076227111978025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-1412738044789280989 : Int) * (-1412738044789280989 : Int) * (3703179249987585076227111978025000000 : Int) = (1995828783195040497755455511596818121 : Int) * 1924364635402445000 * 1924364635402445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082P04U * q11EdgeS005G029082P04U) = N3.frac (1995828783195040497755455511596818121) (3703179249987585076227111978025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P04U ^ 2) = (q11EdgeS005G029082P04U * q11EdgeS005G029082P04U) := pow_two q11EdgeS005G029082P04U
  have hBridge8 : (q11EdgeS005G029082P04U ^ 2) = N3.frac (1995828783195040497755455511596818121) (3703179249987585076227111978025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082Y = N3.frac (217210129650000) (384872927080489) := by simp only [q11EdgeS005G029082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (148127169999503403049084479121 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (217210129650000 : Int) * (217210129650000 : Int) * (148127169999503403049084479121 : Int) = (47180240422569809122500000000 : Int) * 384872927080489 * 384872927080489 := by decide +kernel
  have hBridge14 : (q11EdgeS005G029082Y * q11EdgeS005G029082Y) = N3.frac (47180240422569809122500000000) (148127169999503403049084479121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G029082Y ^ 2) = (q11EdgeS005G029082Y * q11EdgeS005G029082Y) := pow_two q11EdgeS005G029082Y
  have hBridge16 : (q11EdgeS005G029082Y ^ 2) = N3.frac (47180240422569809122500000000) (148127169999503403049084479121) := hBridge15.trans hBridge14
  have hInt17 : (3703179249987585076227111978025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (148127169999503403049084479121 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3703179249987585076227111978025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((1995828783195040497755455511596818121 : Int) * 148127169999503403049084479121 + (47180240422569809122500000000 : Int) * 3703179249987585076227111978025000000) * (3703179249987585076227111978025000000 : Int) = (3175334793759285725817955511596818121 : Int) * 3703179249987585076227111978025000000 * 148127169999503403049084479121 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G029082P04U ^ 2) + (q11EdgeS005G029082Y ^ 2)) = N3.frac (3175334793759285725817955511596818121) (3703179249987585076227111978025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G029082P04LogArgument = N3.frac (3175334793759285725817955511596818121) (3703179249987585076227111978025000000) := by simp only [q11EdgeS005G029082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (3703179249987585076227111978025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (3703179249987585076227111978025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3175334793759285725817955511596818121 : Int) * 3703179249987585076227111978025000000 = (3175334793759285725817955511596818121 : Int) * 3703179249987585076227111978025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G029082P04U ^ 2) + (q11EdgeS005G029082Y ^ 2)) = q11EdgeS005G029082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G029082P04AtanArgument_exact : q11EdgeS005G029082P04U / q11EdgeS005G029082Y = q11EdgeS005G029082P04AtanArgument := by
  have hBridge1 : q11EdgeS005G029082P04U = N3.frac (-1412738044789280989) (1924364635402445000) := by simp only [q11EdgeS005G029082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082Y = N3.frac (217210129650000) (384872927080489) := by simp only [q11EdgeS005G029082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1086050648250000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (217210129650000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-1412738044789280989 : Int) * 384872927080489 * (1086050648250000000 : Int) = (-1412738044789280989 : Int) * 1924364635402445000 * (217210129650000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082P04U / q11EdgeS005G029082Y) = N3.frac (-1412738044789280989) (1086050648250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G029082P04AtanArgument = N3.frac (-1412738044789280989) (1086050648250000000) := by simp only [q11EdgeS005G029082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1086050648250000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1086050648250000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-1412738044789280989 : Int) * 1086050648250000000 = (-1412738044789280989 : Int) * 1086050648250000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G029082P04U / q11EdgeS005G029082Y) = q11EdgeS005G029082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G029082P04LogK : Int := 0
def q11EdgeS005G029082P04LogDown : Rat := ((942789233827 : Rat) / 1099511627776)
def q11EdgeS005G029082P04LogUp : Rat := ((235697308457 : Rat) / 274877906944)
def q11EdgeS005G029082P04LogY : Rat := ((-156722393949 : Rat) / 2042300861603)
theorem q11EdgeS005G029082P04LogK_exact : logRed q11EdgeS005G029082P04LogArgument = q11EdgeS005G029082P04LogK := by
  have hBridge1 : q11EdgeS005G029082P04LogArgument = N3.frac (3175334793759285725817955511596818121) (3703179249987585076227111978025000000) := by simp only [q11EdgeS005G029082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (3703179249987585076227111978025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (1105368007949526502604117986328348281 : Int) * 3175334793759285725817955511596818121 + (-947810856188581538778351538499324364 : Int) * 3703179249987585076227111978025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G029082P04LogArgument.num = (3175334793759285725817955511596818121 : Int) ∧ q11EdgeS005G029082P04LogArgument.den = (3703179249987585076227111978025000000 : Nat) := N3.canonical hInt2 (1105368007949526502604117986328348281) (-947810856188581538778351538499324364) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 121 ≤ 3175334793759285725817955511596818121 := by decide +kernel
  have hInt6 : (3175334793759285725817955511596818121 : Nat) < 2 ^ (121 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 3175334793759285725817955511596818121 = 121 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 121 ≤ 3703179249987585076227111978025000000 := by decide +kernel
  have hInt9 : (3703179249987585076227111978025000000 : Nat) < 2 ^ (121 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 3703179249987585076227111978025000000 = 121 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (3703179249987585076227111978025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3703179249987585076227111978025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3175334793759285725817955511596818121 : Int) * 1 * (3703179249987585076227111978025000000 : Int) = (3175334793759285725817955511596818121 : Int) * 3703179249987585076227111978025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G029082P04LogArgument / pow2z (0 : Int)) = N3.frac (3175334793759285725817955511596818121) (3703179249987585076227111978025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3703179249987585076227111978025000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (3175334793759285725817955511596818121 : Int) * 3 ≤ (4 : Int) * 3703179249987585076227111978025000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G029082P04LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (3703179249987585076227111978025000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 3703179249987585076227111978025000000 ≤ (3175334793759285725817955511596818121 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G029082P04LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (121 : Int) - 121 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G029082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G029082P04LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3175334793759285725817955511596818121 : Int) - (Nat.log2 3703179249987585076227111978025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G029082P04LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G029082P04LogDown_exact : rdn (q11EdgeS005G029082P04LogArgument / pow2z q11EdgeS005G029082P04LogK) = q11EdgeS005G029082P04LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G029082P04LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G029082P04LogK]
  have hBridge8 : pow2z q11EdgeS005G029082P04LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082P04LogArgument = N3.frac (3175334793759285725817955511596818121) (3703179249987585076227111978025000000) := by simp only [q11EdgeS005G029082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (3703179249987585076227111978025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3703179249987585076227111978025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3175334793759285725817955511596818121 : Int) * 1 * (3703179249987585076227111978025000000 : Int) = (3175334793759285725817955511596818121 : Int) * 3703179249987585076227111978025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082P04LogArgument / pow2z q11EdgeS005G029082P04LogK) = N3.frac (3175334793759285725817955511596818121) (3703179249987585076227111978025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3703179249987585076227111978025000000 : Nat) := by decide +kernel
  have hInt17 : (942789233827 : Int) * 3703179249987585076227111978025000000 ≤ (3175334793759285725817955511596818121 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (3175334793759285725817955511596818121 : Int) * 1099511627776 < ((942789233827 : Int)+1) * 3703179249987585076227111978025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G029082P04LogArgument / pow2z q11EdgeS005G029082P04LogK)) = N3.frac (942789233827) 1099511627776 := root129_rdn_cert (942789233827 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G029082P04LogDown = N3.frac (942789233827) (1099511627776) := by simp only [q11EdgeS005G029082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (942789233827 : Int) * 1099511627776 = (942789233827 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G029082P04LogArgument / pow2z q11EdgeS005G029082P04LogK)) = q11EdgeS005G029082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G029082P04LogUp_exact : rup (q11EdgeS005G029082P04LogArgument / pow2z q11EdgeS005G029082P04LogK) = q11EdgeS005G029082P04LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G029082P04LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G029082P04LogK]
  have hBridge8 : pow2z q11EdgeS005G029082P04LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082P04LogArgument = N3.frac (3175334793759285725817955511596818121) (3703179249987585076227111978025000000) := by simp only [q11EdgeS005G029082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (3703179249987585076227111978025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3703179249987585076227111978025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3175334793759285725817955511596818121 : Int) * 1 * (3703179249987585076227111978025000000 : Int) = (3175334793759285725817955511596818121 : Int) * 3703179249987585076227111978025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082P04LogArgument / pow2z q11EdgeS005G029082P04LogK) = N3.frac (3175334793759285725817955511596818121) (3703179249987585076227111978025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3703179249987585076227111978025000000 : Nat) := by decide +kernel
  have hInt17 : ((942789233828 : Int)-1) * 3703179249987585076227111978025000000 < (3175334793759285725817955511596818121 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (3175334793759285725817955511596818121 : Int) * 1099511627776 ≤ (942789233828 : Int) * 3703179249987585076227111978025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G029082P04LogArgument / pow2z q11EdgeS005G029082P04LogK)) = N3.frac (942789233828) 1099511627776 := root129_rup_cert (942789233828 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G029082P04LogUp = N3.frac (235697308457) (274877906944) := by simp only [q11EdgeS005G029082P04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (942789233828 : Int) * 274877906944 = (235697308457 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G029082P04LogArgument / pow2z q11EdgeS005G029082P04LogK)) = q11EdgeS005G029082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G029082P04LogY_exact : logCoordinate q11EdgeS005G029082P04LogDown = q11EdgeS005G029082P04LogY := by
  have hBridge1 : q11EdgeS005G029082P04LogDown = N3.frac (942789233827) (1099511627776) := by simp only [q11EdgeS005G029082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((942789233827 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-156722393949 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G029082P04LogDown - (1 : Rat)) = N3.frac (-156722393949) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((942789233827 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2042300861603 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G029082P04LogDown + (1 : Rat)) = N3.frac (2042300861603) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2042300861603 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2042300861603 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-156722393949 : Int) * 1099511627776 * (2042300861603 : Int) = (-156722393949 : Int) * 1099511627776 * (2042300861603 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G029082P04LogDown - (1 : Rat)) / (q11EdgeS005G029082P04LogDown + (1 : Rat))) = N3.frac (-156722393949) (2042300861603) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G029082P04LogDown = ((q11EdgeS005G029082P04LogDown - (1 : Rat)) / (q11EdgeS005G029082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G029082P04LogDown = N3.frac (-156722393949) (2042300861603) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G029082P04LogY = N3.frac (-156722393949) (2042300861603) := by simp only [q11EdgeS005G029082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2042300861603 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2042300861603 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-156722393949 : Int) * 2042300861603 = (-156722393949 : Int) * 2042300861603 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G029082P04LogDown = q11EdgeS005G029082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G029082P04LogH0 : Rat := ((44271059558313821527459743305343887691500628076535728184675800494976869480256318714587872412934532655142828452871996253349188 : Rat) / 44184022361744262078947312627487610273983704284873203315547246878783774754495565209333813067268350623010956445692031359546715)
def q11EdgeS005G029082P04LogH1 : Rat := ((10630753179884480783697751661710247391033902624480103305445863925762140505187492348376108558818930019 : Rat) / 31779500264192495657286618750276937390184364469013115112920783370280251533565783158770412021734416905)
def q11EdgeS005G029082P04LogH2 : Rat := ((510090991069430902817002746702949719109679511968558768342493704240392119328 : Rat) / 2539723092089812212063476347436882751976503854153662262656404229935031473515)
def q11EdgeS005G029082P04LogH3 : Rat := ((17477246349174252614121351993111894711317067259925 : Rat) / 121780267106880516318147192031101020870091939050167)
def q11EdgeS005G029082P04LogH4 : Rat := ((4191088916475806156668828 : Rat) / 37538935283739205437566481)
def q11EdgeS005G029082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G029082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G029082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G029082P04LogP1 : Rat := ((24561908765105551814601 : Rat) / 4170992809304356159729609)
def q11EdgeS005G029082P04LogP2 : Rat := ((603287362185368933305431054941095563876789201 : Rat) / 17397181015268645188306741718728717267155991292881)
def q11EdgeS005G029082P04LogP3 : Rat := ((14817889149138220833517883850303931681905456420033393171551110923801 : Rat) / 72563516916851777487527895641053792913614395832961778933040120855286613529)
def q11EdgeS005G029082P04LogP4 : Rat := ((363955641372580513575536524251374562854539954578933576175470029943067531263589628990218401 : Rat) / 302661907278023768164634464288351784668422518752505858218293174955050014605388411035908685921280161)
def q11EdgeS005G029082P04LogP5 : Rat := ((8939445257938798125440318708121342333491853358592840311633935064306209970374656216303100626567106672504850673001 : Rat) / 1262400638906978916541351789356788864970962979567805809015635625108107850128444720266680373350524303514598755591200895987049)
def q11EdgeS005G029082P04LogP6 : Rat := ((219569838836148226179319878204540317806329081823512157335216951778243121492563380940562826591807946271043734428780632776274791628287601 : Rat) / 5265463987342234091306522393631238466720387058779881263287695745539511348793749212408682951675032824361828774265003645077238898498758241905005833841)
theorem q11EdgeS005G029082P04LogH6_exact : hsum (q11EdgeS005G029082P04LogY ^ 2) 6 0 = q11EdgeS005G029082P04LogH6 := by
  have hBridge1 : q11EdgeS005G029082P04LogY = N3.frac (-156722393949) (2042300861603) := by simp only [q11EdgeS005G029082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2042300861603 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2042300861603 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4170992809304356159729609 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-156722393949 : Int) * (-156722393949 : Int) * (4170992809304356159729609 : Int) = (24561908765105551814601 : Int) * 2042300861603 * 2042300861603 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082P04LogY * q11EdgeS005G029082P04LogY) = N3.frac (24561908765105551814601) (4170992809304356159729609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P04LogY ^ 2) = (q11EdgeS005G029082P04LogY * q11EdgeS005G029082P04LogY) := pow_two q11EdgeS005G029082P04LogY
  have hBridge8 : (q11EdgeS005G029082P04LogY ^ 2) = N3.frac (24561908765105551814601) (4170992809304356159729609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082P04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G029082P04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G029082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G029082P04LogH5_exact : hsum (q11EdgeS005G029082P04LogY ^ 2) 5 1 = q11EdgeS005G029082P04LogH5 := by
  have hBridge1 : q11EdgeS005G029082P04LogY = N3.frac (-156722393949) (2042300861603) := by simp only [q11EdgeS005G029082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2042300861603 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2042300861603 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4170992809304356159729609 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-156722393949 : Int) * (-156722393949 : Int) * (4170992809304356159729609 : Int) = (24561908765105551814601 : Int) * 2042300861603 * 2042300861603 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082P04LogY * q11EdgeS005G029082P04LogY) = N3.frac (24561908765105551814601) (4170992809304356159729609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P04LogY ^ 2) = (q11EdgeS005G029082P04LogY * q11EdgeS005G029082P04LogY) := pow_two q11EdgeS005G029082P04LogY
  have hBridge8 : (q11EdgeS005G029082P04LogY ^ 2) = N3.frac (24561908765105551814601) (4170992809304356159729609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082P04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G029082P04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G029082P04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G029082P04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4170992809304356159729609 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (24561908765105551814601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4170992809304356159729609 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G029082P04LogY ^ 2) * q11EdgeS005G029082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G029082P04LogY ^ 2) * q11EdgeS005G029082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G029082P04LogY ^ 2) * q11EdgeS005G029082P04LogH6)) = q11EdgeS005G029082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G029082P04LogY ^ 2) 5 0 q11EdgeS005G029082P04LogH6 q11EdgeS005G029082P04LogH5 q11EdgeS005G029082P04LogH6_exact hBridge32
theorem q11EdgeS005G029082P04LogH4_exact : hsum (q11EdgeS005G029082P04LogY ^ 2) 4 2 = q11EdgeS005G029082P04LogH4 := by
  have hBridge1 : q11EdgeS005G029082P04LogY = N3.frac (-156722393949) (2042300861603) := by simp only [q11EdgeS005G029082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2042300861603 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2042300861603 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4170992809304356159729609 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-156722393949 : Int) * (-156722393949 : Int) * (4170992809304356159729609 : Int) = (24561908765105551814601 : Int) * 2042300861603 * 2042300861603 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082P04LogY * q11EdgeS005G029082P04LogY) = N3.frac (24561908765105551814601) (4170992809304356159729609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P04LogY ^ 2) = (q11EdgeS005G029082P04LogY * q11EdgeS005G029082P04LogY) := pow_two q11EdgeS005G029082P04LogY
  have hBridge8 : (q11EdgeS005G029082P04LogY ^ 2) = N3.frac (24561908765105551814601) (4170992809304356159729609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082P04LogH4 = N3.frac (4191088916475806156668828) (37538935283739205437566481) := by simp only [q11EdgeS005G029082P04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G029082P04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G029082P04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4170992809304356159729609 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4170992809304356159729609 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (24561908765105551814601 : Int) * (1 : Int) * (4170992809304356159729609 : Int) = (2232900796827777437691 : Int) * 4170992809304356159729609 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G029082P04LogY ^ 2) * q11EdgeS005G029082P04LogH5) = N3.frac (2232900796827777437691) (4170992809304356159729609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4170992809304356159729609 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (37538935283739205437566481 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4170992809304356159729609 + (2232900796827777437691 : Int) * 9) * (37538935283739205437566481 : Int) = (4191088916475806156668828 : Int) * 9 * 4170992809304356159729609 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G029082P04LogY ^ 2) * q11EdgeS005G029082P04LogH5)) = N3.frac (4191088916475806156668828) (37538935283739205437566481) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37538935283739205437566481 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (37538935283739205437566481 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4191088916475806156668828 : Int) * 37538935283739205437566481 = (4191088916475806156668828 : Int) * 37538935283739205437566481 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G029082P04LogY ^ 2) * q11EdgeS005G029082P04LogH5)) = q11EdgeS005G029082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G029082P04LogY ^ 2) 4 1 q11EdgeS005G029082P04LogH5 q11EdgeS005G029082P04LogH4 q11EdgeS005G029082P04LogH5_exact hBridge32
theorem q11EdgeS005G029082P04LogH3_exact : hsum (q11EdgeS005G029082P04LogY ^ 2) 3 3 = q11EdgeS005G029082P04LogH3 := by
  have hBridge1 : q11EdgeS005G029082P04LogY = N3.frac (-156722393949) (2042300861603) := by simp only [q11EdgeS005G029082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2042300861603 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2042300861603 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4170992809304356159729609 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-156722393949 : Int) * (-156722393949 : Int) * (4170992809304356159729609 : Int) = (24561908765105551814601 : Int) * 2042300861603 * 2042300861603 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082P04LogY * q11EdgeS005G029082P04LogY) = N3.frac (24561908765105551814601) (4170992809304356159729609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P04LogY ^ 2) = (q11EdgeS005G029082P04LogY * q11EdgeS005G029082P04LogY) := pow_two q11EdgeS005G029082P04LogY
  have hBridge8 : (q11EdgeS005G029082P04LogY ^ 2) = N3.frac (24561908765105551814601) (4170992809304356159729609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082P04LogH3 = N3.frac (17477246349174252614121351993111894711317067259925) (121780267106880516318147192031101020870091939050167) := by simp only [q11EdgeS005G029082P04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G029082P04LogH4 = N3.frac (4191088916475806156668828) (37538935283739205437566481) := by simp only [q11EdgeS005G029082P04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4170992809304356159729609 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (37538935283739205437566481 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (17397181015268645188306741718728717267155991292881 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (24561908765105551814601 : Int) * (4191088916475806156668828 : Int) * (17397181015268645188306741718728717267155991292881 : Int) = (11437904843658203687801467769025349165867995292 : Int) * 4170992809304356159729609 * 37538935283739205437566481 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G029082P04LogY ^ 2) * q11EdgeS005G029082P04LogH4) = N3.frac (11437904843658203687801467769025349165867995292) (17397181015268645188306741718728717267155991292881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (17397181015268645188306741718728717267155991292881 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (121780267106880516318147192031101020870091939050167 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 17397181015268645188306741718728717267155991292881 + (11437904843658203687801467769025349165867995292 : Int) * 7) * (121780267106880516318147192031101020870091939050167 : Int) = (17477246349174252614121351993111894711317067259925 : Int) * 7 * 17397181015268645188306741718728717267155991292881 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G029082P04LogY ^ 2) * q11EdgeS005G029082P04LogH4)) = N3.frac (17477246349174252614121351993111894711317067259925) (121780267106880516318147192031101020870091939050167) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (121780267106880516318147192031101020870091939050167 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (121780267106880516318147192031101020870091939050167 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (17477246349174252614121351993111894711317067259925 : Int) * 121780267106880516318147192031101020870091939050167 = (17477246349174252614121351993111894711317067259925 : Int) * 121780267106880516318147192031101020870091939050167 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G029082P04LogY ^ 2) * q11EdgeS005G029082P04LogH4)) = q11EdgeS005G029082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G029082P04LogY ^ 2) 3 2 q11EdgeS005G029082P04LogH4 q11EdgeS005G029082P04LogH3 q11EdgeS005G029082P04LogH4_exact hBridge32
theorem q11EdgeS005G029082P04LogH2_exact : hsum (q11EdgeS005G029082P04LogY ^ 2) 2 4 = q11EdgeS005G029082P04LogH2 := by
  have hBridge1 : q11EdgeS005G029082P04LogY = N3.frac (-156722393949) (2042300861603) := by simp only [q11EdgeS005G029082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2042300861603 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2042300861603 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4170992809304356159729609 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-156722393949 : Int) * (-156722393949 : Int) * (4170992809304356159729609 : Int) = (24561908765105551814601 : Int) * 2042300861603 * 2042300861603 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082P04LogY * q11EdgeS005G029082P04LogY) = N3.frac (24561908765105551814601) (4170992809304356159729609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P04LogY ^ 2) = (q11EdgeS005G029082P04LogY * q11EdgeS005G029082P04LogY) := pow_two q11EdgeS005G029082P04LogY
  have hBridge8 : (q11EdgeS005G029082P04LogY ^ 2) = N3.frac (24561908765105551814601) (4170992809304356159729609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082P04LogH2 = N3.frac (510090991069430902817002746702949719109679511968558768342493704240392119328) (2539723092089812212063476347436882751976503854153662262656404229935031473515) := by simp only [q11EdgeS005G029082P04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G029082P04LogH3 = N3.frac (17477246349174252614121351993111894711317067259925) (121780267106880516318147192031101020870091939050167) := by simp only [q11EdgeS005G029082P04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4170992809304356159729609 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (121780267106880516318147192031101020870091939050167 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (507944618417962442412695269487376550395300770830732452531280845987006294703 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (24561908765105551814601 : Int) * (17477246349174252614121351993111894711317067259925 : Int) * (507944618417962442412695269487376550395300770830732452531280845987006294703 : Int) = (429274530293692080861495443114633742875748227565263162242571650677164925 : Int) * 4170992809304356159729609 * 121780267106880516318147192031101020870091939050167 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G029082P04LogY ^ 2) * q11EdgeS005G029082P04LogH3) = N3.frac (429274530293692080861495443114633742875748227565263162242571650677164925) (507944618417962442412695269487376550395300770830732452531280845987006294703) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (507944618417962442412695269487376550395300770830732452531280845987006294703 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2539723092089812212063476347436882751976503854153662262656404229935031473515 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 507944618417962442412695269487376550395300770830732452531280845987006294703 + (429274530293692080861495443114633742875748227565263162242571650677164925 : Int) * 5) * (2539723092089812212063476347436882751976503854153662262656404229935031473515 : Int) = (510090991069430902817002746702949719109679511968558768342493704240392119328 : Int) * 5 * 507944618417962442412695269487376550395300770830732452531280845987006294703 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G029082P04LogY ^ 2) * q11EdgeS005G029082P04LogH3)) = N3.frac (510090991069430902817002746702949719109679511968558768342493704240392119328) (2539723092089812212063476347436882751976503854153662262656404229935031473515) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2539723092089812212063476347436882751976503854153662262656404229935031473515 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2539723092089812212063476347436882751976503854153662262656404229935031473515 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (510090991069430902817002746702949719109679511968558768342493704240392119328 : Int) * 2539723092089812212063476347436882751976503854153662262656404229935031473515 = (510090991069430902817002746702949719109679511968558768342493704240392119328 : Int) * 2539723092089812212063476347436882751976503854153662262656404229935031473515 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G029082P04LogY ^ 2) * q11EdgeS005G029082P04LogH3)) = q11EdgeS005G029082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G029082P04LogY ^ 2) 2 3 q11EdgeS005G029082P04LogH3 q11EdgeS005G029082P04LogH2 q11EdgeS005G029082P04LogH3_exact hBridge32
theorem q11EdgeS005G029082P04LogH1_exact : hsum (q11EdgeS005G029082P04LogY ^ 2) 1 5 = q11EdgeS005G029082P04LogH1 := by
  have hBridge1 : q11EdgeS005G029082P04LogY = N3.frac (-156722393949) (2042300861603) := by simp only [q11EdgeS005G029082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2042300861603 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2042300861603 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4170992809304356159729609 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-156722393949 : Int) * (-156722393949 : Int) * (4170992809304356159729609 : Int) = (24561908765105551814601 : Int) * 2042300861603 * 2042300861603 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082P04LogY * q11EdgeS005G029082P04LogY) = N3.frac (24561908765105551814601) (4170992809304356159729609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P04LogY ^ 2) = (q11EdgeS005G029082P04LogY * q11EdgeS005G029082P04LogY) := pow_two q11EdgeS005G029082P04LogY
  have hBridge8 : (q11EdgeS005G029082P04LogY ^ 2) = N3.frac (24561908765105551814601) (4170992809304356159729609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082P04LogH1 = N3.frac (10630753179884480783697751661710247391033902624480103305445863925762140505187492348376108558818930019) (31779500264192495657286618750276937390184364469013115112920783370280251533565783158770412021734416905) := by simp only [q11EdgeS005G029082P04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G029082P04LogH2 = N3.frac (510090991069430902817002746702949719109679511968558768342493704240392119328) (2539723092089812212063476347436882751976503854153662262656404229935031473515) := by simp only [q11EdgeS005G029082P04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4170992809304356159729609 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2539723092089812212063476347436882751976503854153662262656404229935031473515 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (10593166754730831885762206250092312463394788156337705037640261123426750511188594386256804007244805635 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (24561908765105551814601 : Int) * (510090991069430902817002746702949719109679511968558768342493704240392119328 : Int) * (10593166754730831885762206250092312463394788156337705037640261123426750511188594386256804007244805635 : Int) = (12528808384549632645181803872644975879704822714132755935200934111796664666299320706434850524708128 : Int) * 4170992809304356159729609 * 2539723092089812212063476347436882751976503854153662262656404229935031473515 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G029082P04LogY ^ 2) * q11EdgeS005G029082P04LogH2) = N3.frac (12528808384549632645181803872644975879704822714132755935200934111796664666299320706434850524708128) (10593166754730831885762206250092312463394788156337705037640261123426750511188594386256804007244805635) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (10593166754730831885762206250092312463394788156337705037640261123426750511188594386256804007244805635 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (31779500264192495657286618750276937390184364469013115112920783370280251533565783158770412021734416905 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 10593166754730831885762206250092312463394788156337705037640261123426750511188594386256804007244805635 + (12528808384549632645181803872644975879704822714132755935200934111796664666299320706434850524708128 : Int) * 3) * (31779500264192495657286618750276937390184364469013115112920783370280251533565783158770412021734416905 : Int) = (10630753179884480783697751661710247391033902624480103305445863925762140505187492348376108558818930019 : Int) * 3 * 10593166754730831885762206250092312463394788156337705037640261123426750511188594386256804007244805635 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G029082P04LogY ^ 2) * q11EdgeS005G029082P04LogH2)) = N3.frac (10630753179884480783697751661710247391033902624480103305445863925762140505187492348376108558818930019) (31779500264192495657286618750276937390184364469013115112920783370280251533565783158770412021734416905) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31779500264192495657286618750276937390184364469013115112920783370280251533565783158770412021734416905 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (31779500264192495657286618750276937390184364469013115112920783370280251533565783158770412021734416905 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (10630753179884480783697751661710247391033902624480103305445863925762140505187492348376108558818930019 : Int) * 31779500264192495657286618750276937390184364469013115112920783370280251533565783158770412021734416905 = (10630753179884480783697751661710247391033902624480103305445863925762140505187492348376108558818930019 : Int) * 31779500264192495657286618750276937390184364469013115112920783370280251533565783158770412021734416905 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G029082P04LogY ^ 2) * q11EdgeS005G029082P04LogH2)) = q11EdgeS005G029082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G029082P04LogY ^ 2) 1 4 q11EdgeS005G029082P04LogH2 q11EdgeS005G029082P04LogH1 q11EdgeS005G029082P04LogH2_exact hBridge32
theorem q11EdgeS005G029082P04LogH0_exact : hsum (q11EdgeS005G029082P04LogY ^ 2) 0 6 = q11EdgeS005G029082P04LogH0 := by
  have hBridge1 : q11EdgeS005G029082P04LogY = N3.frac (-156722393949) (2042300861603) := by simp only [q11EdgeS005G029082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2042300861603 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2042300861603 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4170992809304356159729609 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-156722393949 : Int) * (-156722393949 : Int) * (4170992809304356159729609 : Int) = (24561908765105551814601 : Int) * 2042300861603 * 2042300861603 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082P04LogY * q11EdgeS005G029082P04LogY) = N3.frac (24561908765105551814601) (4170992809304356159729609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P04LogY ^ 2) = (q11EdgeS005G029082P04LogY * q11EdgeS005G029082P04LogY) := pow_two q11EdgeS005G029082P04LogY
  have hBridge8 : (q11EdgeS005G029082P04LogY ^ 2) = N3.frac (24561908765105551814601) (4170992809304356159729609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082P04LogH0 = N3.frac (44271059558313821527459743305343887691500628076535728184675800494976869480256318714587872412934532655142828452871996253349188) (44184022361744262078947312627487610273983704284873203315547246878783774754495565209333813067268350623010956445692031359546715) := by simp only [q11EdgeS005G029082P04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G029082P04LogH1 = N3.frac (10630753179884480783697751661710247391033902624480103305445863925762140505187492348376108558818930019) (31779500264192495657286618750276937390184364469013115112920783370280251533565783158770412021734416905) := by simp only [q11EdgeS005G029082P04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4170992809304356159729609 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (31779500264192495657286618750276937390184364469013115112920783370280251533565783158770412021734416905 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (44184022361744262078947312627487610273983704284873203315547246878783774754495565209333813067268350623010956445692031359546715 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (24561908765105551814601 : Int) * (10630753179884480783697751661710247391033902624480103305445863925762140505187492348376108558818930019 : Int) * (44184022361744262078947312627487610273983704284873203315547246878783774754495565209333813067268350623010956445692031359546715 : Int) = (87037196569559448512430677856277417516923791662524869128553616193094725760753505254059345666182032131872007179964893802473 : Int) * 4170992809304356159729609 * 31779500264192495657286618750276937390184364469013115112920783370280251533565783158770412021734416905 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G029082P04LogY ^ 2) * q11EdgeS005G029082P04LogH1) = N3.frac (87037196569559448512430677856277417516923791662524869128553616193094725760753505254059345666182032131872007179964893802473) (44184022361744262078947312627487610273983704284873203315547246878783774754495565209333813067268350623010956445692031359546715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (44184022361744262078947312627487610273983704284873203315547246878783774754495565209333813067268350623010956445692031359546715 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (44184022361744262078947312627487610273983704284873203315547246878783774754495565209333813067268350623010956445692031359546715 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 44184022361744262078947312627487610273983704284873203315547246878783774754495565209333813067268350623010956445692031359546715 + (87037196569559448512430677856277417516923791662524869128553616193094725760753505254059345666182032131872007179964893802473 : Int) * 1) * (44184022361744262078947312627487610273983704284873203315547246878783774754495565209333813067268350623010956445692031359546715 : Int) = (44271059558313821527459743305343887691500628076535728184675800494976869480256318714587872412934532655142828452871996253349188 : Int) * 1 * 44184022361744262078947312627487610273983704284873203315547246878783774754495565209333813067268350623010956445692031359546715 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G029082P04LogY ^ 2) * q11EdgeS005G029082P04LogH1)) = N3.frac (44271059558313821527459743305343887691500628076535728184675800494976869480256318714587872412934532655142828452871996253349188) (44184022361744262078947312627487610273983704284873203315547246878783774754495565209333813067268350623010956445692031359546715) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (44184022361744262078947312627487610273983704284873203315547246878783774754495565209333813067268350623010956445692031359546715 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (44184022361744262078947312627487610273983704284873203315547246878783774754495565209333813067268350623010956445692031359546715 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (44271059558313821527459743305343887691500628076535728184675800494976869480256318714587872412934532655142828452871996253349188 : Int) * 44184022361744262078947312627487610273983704284873203315547246878783774754495565209333813067268350623010956445692031359546715 = (44271059558313821527459743305343887691500628076535728184675800494976869480256318714587872412934532655142828452871996253349188 : Int) * 44184022361744262078947312627487610273983704284873203315547246878783774754495565209333813067268350623010956445692031359546715 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G029082P04LogY ^ 2) * q11EdgeS005G029082P04LogH1)) = q11EdgeS005G029082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G029082P04LogY ^ 2) 0 5 q11EdgeS005G029082P04LogH1 q11EdgeS005G029082P04LogH0 q11EdgeS005G029082P04LogH1_exact hBridge32
theorem q11EdgeS005G029082P04LogP0_exact : (q11EdgeS005G029082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G029082P04LogP0 := by
  have hBridge1 : q11EdgeS005G029082P04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G029082P04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G029082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G029082P04LogP1_exact : (q11EdgeS005G029082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G029082P04LogP1 := by
  have hBridge1 : q11EdgeS005G029082P04LogP1 = N3.frac (24561908765105551814601) (4170992809304356159729609) := by simp only [q11EdgeS005G029082P04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082P04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G029082P04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082P04LogY = N3.frac (-156722393949) (2042300861603) := by simp only [q11EdgeS005G029082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2042300861603 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2042300861603 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4170992809304356159729609 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-156722393949 : Int) * (-156722393949 : Int) * (4170992809304356159729609 : Int) = (24561908765105551814601 : Int) * 2042300861603 * 2042300861603 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082P04LogY * q11EdgeS005G029082P04LogY) = N3.frac (24561908765105551814601) (4170992809304356159729609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P04LogY ^ 2) = (q11EdgeS005G029082P04LogY * q11EdgeS005G029082P04LogY) := pow_two q11EdgeS005G029082P04LogY
  have hBridge10 : (q11EdgeS005G029082P04LogY ^ 2) = N3.frac (24561908765105551814601) (4170992809304356159729609) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4170992809304356159729609 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4170992809304356159729609 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (24561908765105551814601 : Int) * (4170992809304356159729609 : Int) = (24561908765105551814601 : Int) * 1 * 4170992809304356159729609 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082P04LogP0 * (q11EdgeS005G029082P04LogY ^ 2)) = N3.frac (24561908765105551814601) (4170992809304356159729609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4170992809304356159729609 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4170992809304356159729609 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (24561908765105551814601 : Int) * 4170992809304356159729609 = (24561908765105551814601 : Int) * 4170992809304356159729609 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082P04LogP0 * (q11EdgeS005G029082P04LogY ^ 2)) = q11EdgeS005G029082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P04LogY ^ 2) 0 q11EdgeS005G029082P04LogP0 q11EdgeS005G029082P04LogP1 q11EdgeS005G029082P04LogP0_exact hBridge19
theorem q11EdgeS005G029082P04LogP2_exact : (q11EdgeS005G029082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G029082P04LogP2 := by
  have hBridge1 : q11EdgeS005G029082P04LogP2 = N3.frac (603287362185368933305431054941095563876789201) (17397181015268645188306741718728717267155991292881) := by simp only [q11EdgeS005G029082P04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082P04LogP1 = N3.frac (24561908765105551814601) (4170992809304356159729609) := by simp only [q11EdgeS005G029082P04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082P04LogY = N3.frac (-156722393949) (2042300861603) := by simp only [q11EdgeS005G029082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2042300861603 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2042300861603 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4170992809304356159729609 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-156722393949 : Int) * (-156722393949 : Int) * (4170992809304356159729609 : Int) = (24561908765105551814601 : Int) * 2042300861603 * 2042300861603 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082P04LogY * q11EdgeS005G029082P04LogY) = N3.frac (24561908765105551814601) (4170992809304356159729609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P04LogY ^ 2) = (q11EdgeS005G029082P04LogY * q11EdgeS005G029082P04LogY) := pow_two q11EdgeS005G029082P04LogY
  have hBridge10 : (q11EdgeS005G029082P04LogY ^ 2) = N3.frac (24561908765105551814601) (4170992809304356159729609) := hBridge9.trans hBridge8
  have hInt11 : (4170992809304356159729609 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4170992809304356159729609 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (17397181015268645188306741718728717267155991292881 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (24561908765105551814601 : Int) * (24561908765105551814601 : Int) * (17397181015268645188306741718728717267155991292881 : Int) = (603287362185368933305431054941095563876789201 : Int) * 4170992809304356159729609 * 4170992809304356159729609 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082P04LogP1 * (q11EdgeS005G029082P04LogY ^ 2)) = N3.frac (603287362185368933305431054941095563876789201) (17397181015268645188306741718728717267155991292881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17397181015268645188306741718728717267155991292881 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (17397181015268645188306741718728717267155991292881 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (603287362185368933305431054941095563876789201 : Int) * 17397181015268645188306741718728717267155991292881 = (603287362185368933305431054941095563876789201 : Int) * 17397181015268645188306741718728717267155991292881 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082P04LogP1 * (q11EdgeS005G029082P04LogY ^ 2)) = q11EdgeS005G029082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P04LogY ^ 2) 1 q11EdgeS005G029082P04LogP1 q11EdgeS005G029082P04LogP2 q11EdgeS005G029082P04LogP1_exact hBridge19
theorem q11EdgeS005G029082P04LogP3_exact : (q11EdgeS005G029082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G029082P04LogP3 := by
  have hBridge1 : q11EdgeS005G029082P04LogP3 = N3.frac (14817889149138220833517883850303931681905456420033393171551110923801) (72563516916851777487527895641053792913614395832961778933040120855286613529) := by simp only [q11EdgeS005G029082P04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082P04LogP2 = N3.frac (603287362185368933305431054941095563876789201) (17397181015268645188306741718728717267155991292881) := by simp only [q11EdgeS005G029082P04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082P04LogY = N3.frac (-156722393949) (2042300861603) := by simp only [q11EdgeS005G029082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2042300861603 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2042300861603 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4170992809304356159729609 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-156722393949 : Int) * (-156722393949 : Int) * (4170992809304356159729609 : Int) = (24561908765105551814601 : Int) * 2042300861603 * 2042300861603 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082P04LogY * q11EdgeS005G029082P04LogY) = N3.frac (24561908765105551814601) (4170992809304356159729609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P04LogY ^ 2) = (q11EdgeS005G029082P04LogY * q11EdgeS005G029082P04LogY) := pow_two q11EdgeS005G029082P04LogY
  have hBridge10 : (q11EdgeS005G029082P04LogY ^ 2) = N3.frac (24561908765105551814601) (4170992809304356159729609) := hBridge9.trans hBridge8
  have hInt11 : (17397181015268645188306741718728717267155991292881 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4170992809304356159729609 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (72563516916851777487527895641053792913614395832961778933040120855286613529 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (603287362185368933305431054941095563876789201 : Int) * (24561908765105551814601 : Int) * (72563516916851777487527895641053792913614395832961778933040120855286613529 : Int) = (14817889149138220833517883850303931681905456420033393171551110923801 : Int) * 17397181015268645188306741718728717267155991292881 * 4170992809304356159729609 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082P04LogP2 * (q11EdgeS005G029082P04LogY ^ 2)) = N3.frac (14817889149138220833517883850303931681905456420033393171551110923801) (72563516916851777487527895641053792913614395832961778933040120855286613529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (72563516916851777487527895641053792913614395832961778933040120855286613529 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (72563516916851777487527895641053792913614395832961778933040120855286613529 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (14817889149138220833517883850303931681905456420033393171551110923801 : Int) * 72563516916851777487527895641053792913614395832961778933040120855286613529 = (14817889149138220833517883850303931681905456420033393171551110923801 : Int) * 72563516916851777487527895641053792913614395832961778933040120855286613529 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082P04LogP2 * (q11EdgeS005G029082P04LogY ^ 2)) = q11EdgeS005G029082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P04LogY ^ 2) 2 q11EdgeS005G029082P04LogP2 q11EdgeS005G029082P04LogP3 q11EdgeS005G029082P04LogP2_exact hBridge19
theorem q11EdgeS005G029082P04LogP4_exact : (q11EdgeS005G029082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G029082P04LogP4 := by
  have hBridge1 : q11EdgeS005G029082P04LogP4 = N3.frac (363955641372580513575536524251374562854539954578933576175470029943067531263589628990218401) (302661907278023768164634464288351784668422518752505858218293174955050014605388411035908685921280161) := by simp only [q11EdgeS005G029082P04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082P04LogP3 = N3.frac (14817889149138220833517883850303931681905456420033393171551110923801) (72563516916851777487527895641053792913614395832961778933040120855286613529) := by simp only [q11EdgeS005G029082P04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082P04LogY = N3.frac (-156722393949) (2042300861603) := by simp only [q11EdgeS005G029082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2042300861603 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2042300861603 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4170992809304356159729609 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-156722393949 : Int) * (-156722393949 : Int) * (4170992809304356159729609 : Int) = (24561908765105551814601 : Int) * 2042300861603 * 2042300861603 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082P04LogY * q11EdgeS005G029082P04LogY) = N3.frac (24561908765105551814601) (4170992809304356159729609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P04LogY ^ 2) = (q11EdgeS005G029082P04LogY * q11EdgeS005G029082P04LogY) := pow_two q11EdgeS005G029082P04LogY
  have hBridge10 : (q11EdgeS005G029082P04LogY ^ 2) = N3.frac (24561908765105551814601) (4170992809304356159729609) := hBridge9.trans hBridge8
  have hInt11 : (72563516916851777487527895641053792913614395832961778933040120855286613529 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4170992809304356159729609 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (302661907278023768164634464288351784668422518752505858218293174955050014605388411035908685921280161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (14817889149138220833517883850303931681905456420033393171551110923801 : Int) * (24561908765105551814601 : Int) * (302661907278023768164634464288351784668422518752505858218293174955050014605388411035908685921280161 : Int) = (363955641372580513575536524251374562854539954578933576175470029943067531263589628990218401 : Int) * 72563516916851777487527895641053792913614395832961778933040120855286613529 * 4170992809304356159729609 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082P04LogP3 * (q11EdgeS005G029082P04LogY ^ 2)) = N3.frac (363955641372580513575536524251374562854539954578933576175470029943067531263589628990218401) (302661907278023768164634464288351784668422518752505858218293174955050014605388411035908685921280161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (302661907278023768164634464288351784668422518752505858218293174955050014605388411035908685921280161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (302661907278023768164634464288351784668422518752505858218293174955050014605388411035908685921280161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (363955641372580513575536524251374562854539954578933576175470029943067531263589628990218401 : Int) * 302661907278023768164634464288351784668422518752505858218293174955050014605388411035908685921280161 = (363955641372580513575536524251374562854539954578933576175470029943067531263589628990218401 : Int) * 302661907278023768164634464288351784668422518752505858218293174955050014605388411035908685921280161 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082P04LogP3 * (q11EdgeS005G029082P04LogY ^ 2)) = q11EdgeS005G029082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P04LogY ^ 2) 3 q11EdgeS005G029082P04LogP3 q11EdgeS005G029082P04LogP4 q11EdgeS005G029082P04LogP3_exact hBridge19
theorem q11EdgeS005G029082P04LogP5_exact : (q11EdgeS005G029082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G029082P04LogP5 := by
  have hBridge1 : q11EdgeS005G029082P04LogP5 = N3.frac (8939445257938798125440318708121342333491853358592840311633935064306209970374656216303100626567106672504850673001) (1262400638906978916541351789356788864970962979567805809015635625108107850128444720266680373350524303514598755591200895987049) := by simp only [q11EdgeS005G029082P04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082P04LogP4 = N3.frac (363955641372580513575536524251374562854539954578933576175470029943067531263589628990218401) (302661907278023768164634464288351784668422518752505858218293174955050014605388411035908685921280161) := by simp only [q11EdgeS005G029082P04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082P04LogY = N3.frac (-156722393949) (2042300861603) := by simp only [q11EdgeS005G029082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2042300861603 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2042300861603 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4170992809304356159729609 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-156722393949 : Int) * (-156722393949 : Int) * (4170992809304356159729609 : Int) = (24561908765105551814601 : Int) * 2042300861603 * 2042300861603 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082P04LogY * q11EdgeS005G029082P04LogY) = N3.frac (24561908765105551814601) (4170992809304356159729609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P04LogY ^ 2) = (q11EdgeS005G029082P04LogY * q11EdgeS005G029082P04LogY) := pow_two q11EdgeS005G029082P04LogY
  have hBridge10 : (q11EdgeS005G029082P04LogY ^ 2) = N3.frac (24561908765105551814601) (4170992809304356159729609) := hBridge9.trans hBridge8
  have hInt11 : (302661907278023768164634464288351784668422518752505858218293174955050014605388411035908685921280161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4170992809304356159729609 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1262400638906978916541351789356788864970962979567805809015635625108107850128444720266680373350524303514598755591200895987049 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (363955641372580513575536524251374562854539954578933576175470029943067531263589628990218401 : Int) * (24561908765105551814601 : Int) * (1262400638906978916541351789356788864970962979567805809015635625108107850128444720266680373350524303514598755591200895987049 : Int) = (8939445257938798125440318708121342333491853358592840311633935064306209970374656216303100626567106672504850673001 : Int) * 302661907278023768164634464288351784668422518752505858218293174955050014605388411035908685921280161 * 4170992809304356159729609 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082P04LogP4 * (q11EdgeS005G029082P04LogY ^ 2)) = N3.frac (8939445257938798125440318708121342333491853358592840311633935064306209970374656216303100626567106672504850673001) (1262400638906978916541351789356788864970962979567805809015635625108107850128444720266680373350524303514598755591200895987049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1262400638906978916541351789356788864970962979567805809015635625108107850128444720266680373350524303514598755591200895987049 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1262400638906978916541351789356788864970962979567805809015635625108107850128444720266680373350524303514598755591200895987049 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8939445257938798125440318708121342333491853358592840311633935064306209970374656216303100626567106672504850673001 : Int) * 1262400638906978916541351789356788864970962979567805809015635625108107850128444720266680373350524303514598755591200895987049 = (8939445257938798125440318708121342333491853358592840311633935064306209970374656216303100626567106672504850673001 : Int) * 1262400638906978916541351789356788864970962979567805809015635625108107850128444720266680373350524303514598755591200895987049 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082P04LogP4 * (q11EdgeS005G029082P04LogY ^ 2)) = q11EdgeS005G029082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P04LogY ^ 2) 4 q11EdgeS005G029082P04LogP4 q11EdgeS005G029082P04LogP5 q11EdgeS005G029082P04LogP4_exact hBridge19
theorem q11EdgeS005G029082P04LogP6_exact : (q11EdgeS005G029082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G029082P04LogP6 := by
  have hBridge1 : q11EdgeS005G029082P04LogP6 = N3.frac (219569838836148226179319878204540317806329081823512157335216951778243121492563380940562826591807946271043734428780632776274791628287601) (5265463987342234091306522393631238466720387058779881263287695745539511348793749212408682951675032824361828774265003645077238898498758241905005833841) := by simp only [q11EdgeS005G029082P04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082P04LogP5 = N3.frac (8939445257938798125440318708121342333491853358592840311633935064306209970374656216303100626567106672504850673001) (1262400638906978916541351789356788864970962979567805809015635625108107850128444720266680373350524303514598755591200895987049) := by simp only [q11EdgeS005G029082P04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082P04LogY = N3.frac (-156722393949) (2042300861603) := by simp only [q11EdgeS005G029082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2042300861603 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2042300861603 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4170992809304356159729609 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-156722393949 : Int) * (-156722393949 : Int) * (4170992809304356159729609 : Int) = (24561908765105551814601 : Int) * 2042300861603 * 2042300861603 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082P04LogY * q11EdgeS005G029082P04LogY) = N3.frac (24561908765105551814601) (4170992809304356159729609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P04LogY ^ 2) = (q11EdgeS005G029082P04LogY * q11EdgeS005G029082P04LogY) := pow_two q11EdgeS005G029082P04LogY
  have hBridge10 : (q11EdgeS005G029082P04LogY ^ 2) = N3.frac (24561908765105551814601) (4170992809304356159729609) := hBridge9.trans hBridge8
  have hInt11 : (1262400638906978916541351789356788864970962979567805809015635625108107850128444720266680373350524303514598755591200895987049 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4170992809304356159729609 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5265463987342234091306522393631238466720387058779881263287695745539511348793749212408682951675032824361828774265003645077238898498758241905005833841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8939445257938798125440318708121342333491853358592840311633935064306209970374656216303100626567106672504850673001 : Int) * (24561908765105551814601 : Int) * (5265463987342234091306522393631238466720387058779881263287695745539511348793749212408682951675032824361828774265003645077238898498758241905005833841 : Int) = (219569838836148226179319878204540317806329081823512157335216951778243121492563380940562826591807946271043734428780632776274791628287601 : Int) * 1262400638906978916541351789356788864970962979567805809015635625108107850128444720266680373350524303514598755591200895987049 * 4170992809304356159729609 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082P04LogP5 * (q11EdgeS005G029082P04LogY ^ 2)) = N3.frac (219569838836148226179319878204540317806329081823512157335216951778243121492563380940562826591807946271043734428780632776274791628287601) (5265463987342234091306522393631238466720387058779881263287695745539511348793749212408682951675032824361828774265003645077238898498758241905005833841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5265463987342234091306522393631238466720387058779881263287695745539511348793749212408682951675032824361828774265003645077238898498758241905005833841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5265463987342234091306522393631238466720387058779881263287695745539511348793749212408682951675032824361828774265003645077238898498758241905005833841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (219569838836148226179319878204540317806329081823512157335216951778243121492563380940562826591807946271043734428780632776274791628287601 : Int) * 5265463987342234091306522393631238466720387058779881263287695745539511348793749212408682951675032824361828774265003645077238898498758241905005833841 = (219569838836148226179319878204540317806329081823512157335216951778243121492563380940562826591807946271043734428780632776274791628287601 : Int) * 5265463987342234091306522393631238466720387058779881263287695745539511348793749212408682951675032824361828774265003645077238898498758241905005833841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082P04LogP5 * (q11EdgeS005G029082P04LogY ^ 2)) = q11EdgeS005G029082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P04LogY ^ 2) 5 q11EdgeS005G029082P04LogP5 q11EdgeS005G029082P04LogP6 q11EdgeS005G029082P04LogP5_exact hBridge19
def q11EdgeS005G029082P04LogPositive : QI := ⟨((-10567587249 : Rat) / 68719476736), ((-169081395981 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G029082P04LogPositive_exact : logPos q11EdgeS005G029082P04LogArgument q11EdgeS005G029082P04LogK = q11EdgeS005G029082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G029082P04LogArgument q11EdgeS005G029082P04LogK q11EdgeS005G029082P04LogDown q11EdgeS005G029082P04LogUp q11EdgeS005G029082P04LogY q11EdgeS005G029082P04LogH0 q11EdgeS005G029082P04LogP6 q11EdgeS005G029082P04LogPositive
    q11EdgeS005G029082P04LogDown_exact q11EdgeS005G029082P04LogUp_exact q11EdgeS005G029082P04LogY_exact q11EdgeS005G029082P04LogH0_exact q11EdgeS005G029082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082P04LogDown = N3.frac (942789233827) (1099511627776) := by simp only [q11EdgeS005G029082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G029082P04LogUp = N3.frac (235697308457) (274877906944) := by simp only [q11EdgeS005G029082P04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G029082P04LogY = N3.frac (-156722393949) (2042300861603) := by simp only [q11EdgeS005G029082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G029082P04LogH0 = N3.frac (44271059558313821527459743305343887691500628076535728184675800494976869480256318714587872412934532655142828452871996253349188) (44184022361744262078947312627487610273983704284873203315547246878783774754495565209333813067268350623010956445692031359546715) := by simp only [q11EdgeS005G029082P04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G029082P04LogP6 = N3.frac (219569838836148226179319878204540317806329081823512157335216951778243121492563380940562826591807946271043734428780632776274791628287601) (5265463987342234091306522393631238466720387058779881263287695745539511348793749212408682951675032824361828774265003645077238898498758241905005833841) := by simp only [q11EdgeS005G029082P04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (942789233827 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G029082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2042300861603 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-156722393949 : Int) * 1 < (0 : Int) * 2042300861603 := by decide +kernel
  have hBridge16 : q11EdgeS005G029082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G029082P04LogY) = N3.frac (156722393949) (2042300861603) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-156722393949) (2042300861603))
  have hInt18 : (2042300861603 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (44184022361744262078947312627487610273983704284873203315547246878783774754495565209333813067268350623010956445692031359546715 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (90237066938476525389775536586359348243764394156178106090948738585994655681842972624664917484923492674987978187145942123193551524028284145 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-156722393949 : Int) * (44271059558313821527459743305343887691500628076535728184675800494976869480256318714587872412934532655142828452871996253349188 : Int) * (90237066938476525389775536586359348243764394156178106090948738585994655681842972624664917484923492674987978187145942123193551524028284145 : Int) = (-6938266436637700675598222811538520163706573612391762515732343430020694134327485659084141833477675029925499321653131177287443452395263412 : Int) * 2042300861603 * 44184022361744262078947312627487610273983704284873203315547246878783774754495565209333813067268350623010956445692031359546715 := by decide +kernel
  have hBridge22 : (q11EdgeS005G029082P04LogY * q11EdgeS005G029082P04LogH0) = N3.frac (-6938266436637700675598222811538520163706573612391762515732343430020694134327485659084141833477675029925499321653131177287443452395263412) (90237066938476525389775536586359348243764394156178106090948738585994655681842972624664917484923492674987978187145942123193551524028284145) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (90237066938476525389775536586359348243764394156178106090948738585994655681842972624664917484923492674987978187145942123193551524028284145 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (90237066938476525389775536586359348243764394156178106090948738585994655681842972624664917484923492674987978187145942123193551524028284145 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-6938266436637700675598222811538520163706573612391762515732343430020694134327485659084141833477675029925499321653131177287443452395263412 : Int) * (90237066938476525389775536586359348243764394156178106090948738585994655681842972624664917484923492674987978187145942123193551524028284145 : Int) = (-13876532873275401351196445623077040327413147224783525031464686860041388268654971318168283666955350059850998643306262354574886904790526824 : Int) * 1 * 90237066938476525389775536586359348243764394156178106090948738585994655681842972624664917484923492674987978187145942123193551524028284145 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G029082P04LogY * q11EdgeS005G029082P04LogH0)) = N3.frac (-13876532873275401351196445623077040327413147224783525031464686860041388268654971318168283666955350059850998643306262354574886904790526824) (90237066938476525389775536586359348243764394156178106090948738585994655681842972624664917484923492674987978187145942123193551524028284145) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2042300861603 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (5265463987342234091306522393631238466720387058779881263287695745539511348793749212408682951675032824361828774265003645077238898498758241905005833841 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (10753661638088612570706230456486692240439003131831802509934497113583861471721070671242955851164376749257469474306174337391180611888280620668190914532215754907123 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (156722393949 : Int) * (219569838836148226179319878204540317806329081823512157335216951778243121492563380940562826591807946271043734428780632776274791628287601 : Int) * (10753661638088612570706230456486692240439003131831802509934497113583861471721070671242955851164376749257469474306174337391180611888280620668190914532215754907123 : Int) = (34411510781397261965032925068858666487697165847079927612680741167972754573656987061618245462906297971639141678555492813664839474246376576194126349 : Int) * 2042300861603 * 5265463987342234091306522393631238466720387058779881263287695745539511348793749212408682951675032824361828774265003645077238898498758241905005833841 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G029082P04LogY) * q11EdgeS005G029082P04LogP6) = N3.frac (34411510781397261965032925068858666487697165847079927612680741167972754573656987061618245462906297971639141678555492813664839474246376576194126349) (10753661638088612570706230456486692240439003131831802509934497113583861471721070671242955851164376749257469474306174337391180611888280620668190914532215754907123) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2042300861603 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2042300861603 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4170992809304356159729609 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-156722393949 : Int) * (-156722393949 : Int) * (4170992809304356159729609 : Int) = (24561908765105551814601 : Int) * 2042300861603 * 2042300861603 := by decide +kernel
  have hBridge37 : (q11EdgeS005G029082P04LogY * q11EdgeS005G029082P04LogY) = N3.frac (24561908765105551814601) (4170992809304356159729609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G029082P04LogY ^ 2) = (q11EdgeS005G029082P04LogY * q11EdgeS005G029082P04LogY) := pow_two q11EdgeS005G029082P04LogY
  have hBridge39 : (q11EdgeS005G029082P04LogY ^ 2) = N3.frac (24561908765105551814601) (4170992809304356159729609) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4170992809304356159729609 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4170992809304356159729609 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4170992809304356159729609 - (24561908765105551814601 : Int) * 1) * (4170992809304356159729609 : Int) = (4146430900539250607915008 : Int) * 1 * 4170992809304356159729609 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G029082P04LogY ^ 2)) = N3.frac (4146430900539250607915008) (4170992809304356159729609) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (10753661638088612570706230456486692240439003131831802509934497113583861471721070671242955851164376749257469474306174337391180611888280620668190914532215754907123 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4170992809304356159729609 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (10690336077935081628681159002362566237245661054009775800872135064762893386871515251715666736517250536691231813580003239139941644358742728596719800093079949541376 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4146430900539250607915008 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (34411510781397261965032925068858666487697165847079927612680741167972754573656987061618245462906297971639141678555492813664839474246376576194126349 : Int) * 4170992809304356159729609 * (10690336077935081628681159002362566237245661054009775800872135064762893386871515251715666736517250536691231813580003239139941644358742728596719800093079949541376 : Int) = (34411510781397261965032925068858666487697165847079927612680741167972754573656987061618245462906297971639141678555492813664839474246376576194126349 : Int) * 10753661638088612570706230456486692240439003131831802509934497113583861471721070671242955851164376749257469474306174337391180611888280620668190914532215754907123 * (4146430900539250607915008 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G029082P04LogY) * q11EdgeS005G029082P04LogP6) / ((1 : Rat) - (q11EdgeS005G029082P04LogY ^ 2))) = N3.frac (34411510781397261965032925068858666487697165847079927612680741167972754573656987061618245462906297971639141678555492813664839474246376576194126349) (10690336077935081628681159002362566237245661054009775800872135064762893386871515251715666736517250536691231813580003239139941644358742728596719800093079949541376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (10690336077935081628681159002362566237245661054009775800872135064762893386871515251715666736517250536691231813580003239139941644358742728596719800093079949541376 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (5345168038967540814340579501181283118622830527004887900436067532381446693435757625857833368258625268345615906790001619569970822179371364298359900046539974770688 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (34411510781397261965032925068858666487697165847079927612680741167972754573656987061618245462906297971639141678555492813664839474246376576194126349 : Int) * (5345168038967540814340579501181283118622830527004887900436067532381446693435757625857833368258625268345615906790001619569970822179371364298359900046539974770688 : Int) = (34411510781397261965032925068858666487697165847079927612680741167972754573656987061618245462906297971639141678555492813664839474246376576194126349 : Int) * 1 * 10690336077935081628681159002362566237245661054009775800872135064762893386871515251715666736517250536691231813580003239139941644358742728596719800093079949541376 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G029082P04LogY) * q11EdgeS005G029082P04LogP6) / ((1 : Rat) - (q11EdgeS005G029082P04LogY ^ 2)))) = N3.frac (34411510781397261965032925068858666487697165847079927612680741167972754573656987061618245462906297971639141678555492813664839474246376576194126349) (5345168038967540814340579501181283118622830527004887900436067532381446693435757625857833368258625268345615906790001619569970822179371364298359900046539974770688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge61 : (q11EdgeS005G029082P04LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G029082P04LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge62 : (q11EdgeS005G029082P04LogK : Rat) = N3.frac (0) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G029082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((235697308457 : Int) * 1099511627776 - (942789233827 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G029082P04LogUp - q11EdgeS005G029082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (942789233827 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (942789233827 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (942789233827 : Int) = (1 : Int) * 1099511627776 * (942789233827 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G029082P04LogUp - q11EdgeS005G029082P04LogDown) / q11EdgeS005G029082P04LogDown) = N3.frac (1) (942789233827) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (90237066938476525389775536586359348243764394156178106090948738585994655681842972624664917484923492674987978187145942123193551524028284145 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (5345168038967540814340579501181283118622830527004887900436067532381446693435757625857833368258625268345615906790001619569970822179371364298359900046539974770688 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (26725840194837704071702897505906415593114152635024439502180337661907233467178788129289166841293126341728079533950008097849854110896856821491799500232699873853440 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-13876532873275401351196445623077040327413147224783525031464686860041388268654971318168283666955350059850998643306262354574886904790526824 : Int) * 5345168038967540814340579501181283118622830527004887900436067532381446693435757625857833368258625268345615906790001619569970822179371364298359900046539974770688 - (34411510781397261965032925068858666487697165847079927612680741167972754573656987061618245462906297971639141678555492813664839474246376576194126349 : Int) * 90237066938476525389775536586359348243764394156178106090948738585994655681842972624664917484923492674987978187145942123193551524028284145) * (26725840194837704071702897505906415593114152635024439502180337661907233467178788129289166841293126341728079533950008097849854110896856821491799500232699873853440 : Int) = (-4109863192721446140423124625581801951209225381910520549974891127350301814875922533465320124252755055508129776751914101854056238481849177426797125787906151787073 : Int) * 90237066938476525389775536586359348243764394156178106090948738585994655681842972624664917484923492674987978187145942123193551524028284145 * 5345168038967540814340579501181283118622830527004887900436067532381446693435757625857833368258625268345615906790001619569970822179371364298359900046539974770688 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G029082P04LogY * q11EdgeS005G029082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G029082P04LogY) * q11EdgeS005G029082P04LogP6) / ((1 : Rat) - (q11EdgeS005G029082P04LogY ^ 2))))) = N3.frac (-4109863192721446140423124625581801951209225381910520549974891127350301814875922533465320124252755055508129776751914101854056238481849177426797125787906151787073) (26725840194837704071702897505906415593114152635024439502180337661907233467178788129289166841293126341728079533950008097849854110896856821491799500232699873853440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G029082P04LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (26725840194837704071702897505906415593114152635024439502180337661907233467178788129289166841293126341728079533950008097849854110896856821491799500232699873853440 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (26725840194837704071702897505906415593114152635024439502180337661907233467178788129289166841293126341728079533950008097849854110896856821491799500232699873853440 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-4109863192721446140423124625581801951209225381910520549974891127350301814875922533465320124252755055508129776751914101854056238481849177426797125787906151787073 : Int) * 1 + (0 : Int) * 26725840194837704071702897505906415593114152635024439502180337661907233467178788129289166841293126341728079533950008097849854110896856821491799500232699873853440) * (26725840194837704071702897505906415593114152635024439502180337661907233467178788129289166841293126341728079533950008097849854110896856821491799500232699873853440 : Int) = (-4109863192721446140423124625581801951209225381910520549974891127350301814875922533465320124252755055508129776751914101854056238481849177426797125787906151787073 : Int) * 26725840194837704071702897505906415593114152635024439502180337661907233467178788129289166841293126341728079533950008097849854110896856821491799500232699873853440 * 1 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G029082P04LogY * q11EdgeS005G029082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G029082P04LogY) * q11EdgeS005G029082P04LogP6) / ((1 : Rat) - (q11EdgeS005G029082P04LogY ^ 2))))) + ((q11EdgeS005G029082P04LogK : Rat) * L2.lo)) = N3.frac (-4109863192721446140423124625581801951209225381910520549974891127350301814875922533465320124252755055508129776751914101854056238481849177426797125787906151787073) (26725840194837704071702897505906415593114152635024439502180337661907233467178788129289166841293126341728079533950008097849854110896856821491799500232699873853440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (90237066938476525389775536586359348243764394156178106090948738585994655681842972624664917484923492674987978187145942123193551524028284145 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (5345168038967540814340579501181283118622830527004887900436067532381446693435757625857833368258625268345615906790001619569970822179371364298359900046539974770688 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (26725840194837704071702897505906415593114152635024439502180337661907233467178788129289166841293126341728079533950008097849854110896856821491799500232699873853440 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-13876532873275401351196445623077040327413147224783525031464686860041388268654971318168283666955350059850998643306262354574886904790526824 : Int) * 5345168038967540814340579501181283118622830527004887900436067532381446693435757625857833368258625268345615906790001619569970822179371364298359900046539974770688 + (34411510781397261965032925068858666487697165847079927612680741167972754573656987061618245462906297971639141678555492813664839474246376576194126349 : Int) * 90237066938476525389775536586359348243764394156178106090948738585994655681842972624664917484923492674987978187145942123193551524028284145) * (26725840194837704071702897505906415593114152635024439502180337661907233467178788129289166841293126341728079533950008097849854110896856821491799500232699873853440 : Int) = (-4109863192721102025315310652962151621958536795245643578316420328074175007464242805919583554382138873053500713772197710437270683553712529032054662022144210523583 : Int) * 90237066938476525389775536586359348243764394156178106090948738585994655681842972624664917484923492674987978187145942123193551524028284145 * 5345168038967540814340579501181283118622830527004887900436067532381446693435757625857833368258625268345615906790001619569970822179371364298359900046539974770688 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G029082P04LogY * q11EdgeS005G029082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G029082P04LogY) * q11EdgeS005G029082P04LogP6) / ((1 : Rat) - (q11EdgeS005G029082P04LogY ^ 2))))) = N3.frac (-4109863192721102025315310652962151621958536795245643578316420328074175007464242805919583554382138873053500713772197710437270683553712529032054662022144210523583) (26725840194837704071702897505906415593114152635024439502180337661907233467178788129289166841293126341728079533950008097849854110896856821491799500232699873853440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (26725840194837704071702897505906415593114152635024439502180337661907233467178788129289166841293126341728079533950008097849854110896856821491799500232699873853440 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (942789233827 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (26725840194837704071702897505906415593114152635024439502180337661907233467178788129289166841293126341728079533950008097849854110896856821491799500232699873853440 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-4109863192721102025315310652962151621958536795245643578316420328074175007464242805919583554382138873053500713772197710437270683553712529032054662022144210523583 : Int) * 942789233827 + (1 : Int) * 26725840194837704071702897505906415593114152635024439502180337661907233467178788129289166841293126341728079533950008097849854110896856821491799500232699873853440) * (26725840194837704071702897505906415593114152635024439502180337661907233467178788129289166841293126341728079533950008097849854110896856821491799500232699873853440 : Int) = (-4109863192692754395499523168025901138215870563992736196641994656247023045217711124655360750382661178621955298523655069175047821729842349786428700800163295548863 : Int) * 26725840194837704071702897505906415593114152635024439502180337661907233467178788129289166841293126341728079533950008097849854110896856821491799500232699873853440 * 942789233827 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G029082P04LogY * q11EdgeS005G029082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G029082P04LogY) * q11EdgeS005G029082P04LogP6) / ((1 : Rat) - (q11EdgeS005G029082P04LogY ^ 2))))) + ((q11EdgeS005G029082P04LogUp - q11EdgeS005G029082P04LogDown) / q11EdgeS005G029082P04LogDown)) = N3.frac (-4109863192692754395499523168025901138215870563992736196641994656247023045217711124655360750382661178621955298523655069175047821729842349786428700800163295548863) (26725840194837704071702897505906415593114152635024439502180337661907233467178788129289166841293126341728079533950008097849854110896856821491799500232699873853440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G029082P04LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (26725840194837704071702897505906415593114152635024439502180337661907233467178788129289166841293126341728079533950008097849854110896856821491799500232699873853440 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (26725840194837704071702897505906415593114152635024439502180337661907233467178788129289166841293126341728079533950008097849854110896856821491799500232699873853440 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-4109863192692754395499523168025901138215870563992736196641994656247023045217711124655360750382661178621955298523655069175047821729842349786428700800163295548863 : Int) * 1 + (0 : Int) * 26725840194837704071702897505906415593114152635024439502180337661907233467178788129289166841293126341728079533950008097849854110896856821491799500232699873853440) * (26725840194837704071702897505906415593114152635024439502180337661907233467178788129289166841293126341728079533950008097849854110896856821491799500232699873853440 : Int) = (-4109863192692754395499523168025901138215870563992736196641994656247023045217711124655360750382661178621955298523655069175047821729842349786428700800163295548863 : Int) * 26725840194837704071702897505906415593114152635024439502180337661907233467178788129289166841293126341728079533950008097849854110896856821491799500232699873853440 * 1 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G029082P04LogY * q11EdgeS005G029082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G029082P04LogY) * q11EdgeS005G029082P04LogP6) / ((1 : Rat) - (q11EdgeS005G029082P04LogY ^ 2))))) + ((q11EdgeS005G029082P04LogUp - q11EdgeS005G029082P04LogDown) / q11EdgeS005G029082P04LogDown)) + ((q11EdgeS005G029082P04LogK : Rat) * L2.hi)) = N3.frac (-4109863192692754395499523168025901138215870563992736196641994656247023045217711124655360750382661178621955298523655069175047821729842349786428700800163295548863) (26725840194837704071702897505906415593114152635024439502180337661907233467178788129289166841293126341728079533950008097849854110896856821491799500232699873853440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (26725840194837704071702897505906415593114152635024439502180337661907233467178788129289166841293126341728079533950008097849854110896856821491799500232699873853440 : Nat) := by decide +kernel
  have hInt114 : (-169081395984 : Int) * 26725840194837704071702897505906415593114152635024439502180337661907233467178788129289166841293126341728079533950008097849854110896856821491799500232699873853440 ≤ (-4109863192721446140423124625581801951209225381910520549974891127350301814875922533465320124252755055508129776751914101854056238481849177426797125787906151787073 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (-4109863192721446140423124625581801951209225381910520549974891127350301814875922533465320124252755055508129776751914101854056238481849177426797125787906151787073 : Int) * 1099511627776 < ((-169081395984 : Int)+1) * 26725840194837704071702897505906415593114152635024439502180337661907233467178788129289166841293126341728079533950008097849854110896856821491799500232699873853440 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G029082P04LogY * q11EdgeS005G029082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G029082P04LogY) * q11EdgeS005G029082P04LogP6) / ((1 : Rat) - (q11EdgeS005G029082P04LogY ^ 2))))) + ((q11EdgeS005G029082P04LogK : Rat) * L2.lo))) = N3.frac (-169081395984) 1099511627776 := root129_rdn_cert (-169081395984 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (26725840194837704071702897505906415593114152635024439502180337661907233467178788129289166841293126341728079533950008097849854110896856821491799500232699873853440 : Nat) := by decide +kernel
  have hInt118 : ((-169081395981 : Int)-1) * 26725840194837704071702897505906415593114152635024439502180337661907233467178788129289166841293126341728079533950008097849854110896856821491799500232699873853440 < (-4109863192692754395499523168025901138215870563992736196641994656247023045217711124655360750382661178621955298523655069175047821729842349786428700800163295548863 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (-4109863192692754395499523168025901138215870563992736196641994656247023045217711124655360750382661178621955298523655069175047821729842349786428700800163295548863 : Int) * 1099511627776 ≤ (-169081395981 : Int) * 26725840194837704071702897505906415593114152635024439502180337661907233467178788129289166841293126341728079533950008097849854110896856821491799500232699873853440 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G029082P04LogY * q11EdgeS005G029082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G029082P04LogY) * q11EdgeS005G029082P04LogP6) / ((1 : Rat) - (q11EdgeS005G029082P04LogY ^ 2))))) + ((q11EdgeS005G029082P04LogUp - q11EdgeS005G029082P04LogDown) / q11EdgeS005G029082P04LogDown)) + ((q11EdgeS005G029082P04LogK : Rat) * L2.hi))) = N3.frac (-169081395981) 1099511627776 := root129_rup_cert (-169081395981 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G029082P04LogPositive.lo = N3.frac (-10567587249) (68719476736) := by simp only [q11EdgeS005G029082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G029082P04LogPositive.hi = N3.frac (-169081395981) (1099511627776) := by simp only [q11EdgeS005G029082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (-169081395984 : Int) * 68719476736 = (-10567587249 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G029082P04LogY * q11EdgeS005G029082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G029082P04LogY) * q11EdgeS005G029082P04LogP6) / ((1 : Rat) - (q11EdgeS005G029082P04LogY ^ 2))))) + ((q11EdgeS005G029082P04LogK : Rat) * L2.lo))) = q11EdgeS005G029082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (-169081395981 : Int) * 1099511627776 = (-169081395981 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G029082P04LogY * q11EdgeS005G029082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G029082P04LogY) * q11EdgeS005G029082P04LogP6) / ((1 : Rat) - (q11EdgeS005G029082P04LogY ^ 2))))) + ((q11EdgeS005G029082P04LogUp - q11EdgeS005G029082P04LogDown) / q11EdgeS005G029082P04LogDown)) + ((q11EdgeS005G029082P04LogK : Rat) * L2.hi))) = q11EdgeS005G029082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G029082P04LogValue : QI := ⟨((-10567587249 : Rat) / 68719476736), ((-169081395981 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G029082P04LogValue_exact : logI q11EdgeS005G029082P04LogArgument = q11EdgeS005G029082P04LogValue := by
  refine q11LogI082_exact q11EdgeS005G029082P04LogArgument q11EdgeS005G029082P04LogK q11EdgeS005G029082P04LogPositive q11EdgeS005G029082P04LogValue q11EdgeS005G029082P04LogK_exact q11EdgeS005G029082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082P04LogArgument = N3.frac (3175334793759285725817955511596818121) (3703179249987585076227111978025000000) := by simp only [q11EdgeS005G029082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (3703179249987585076227111978025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 3703179249987585076227111978025000000 < (3175334793759285725817955511596818121 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G029082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G029082P04LogPositive.lo = N3.frac (-10567587249) (68719476736) := by simp only [q11EdgeS005G029082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G029082P04LogPositive.hi = N3.frac (-169081395981) (1099511627776) := by simp only [q11EdgeS005G029082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G029082P04LogValue.lo = N3.frac (-10567587249) (68719476736) := by simp only [q11EdgeS005G029082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G029082P04LogValue.hi = N3.frac (-169081395981) (1099511627776) := by simp only [q11EdgeS005G029082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-10567587249 : Int) * 68719476736 = (-10567587249 : Int) * 68719476736 := by decide +kernel
  have hBridge16 : q11EdgeS005G029082P04LogPositive.lo = q11EdgeS005G029082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-169081395981 : Int) * 1099511627776 = (-169081395981 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G029082P04LogPositive.hi = q11EdgeS005G029082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G029082P04AtanMagnitude : Rat := ((1412738044789280989 : Rat) / 1086050648250000000)
def q11EdgeS005G029082P04AtanReduced : Rat := ((1086050648250000000 : Rat) / 1412738044789280989)
def q11EdgeS005G029082P04AtanRatio : Rat := ((105988458632157033 : Rat) / 8909104123907123956)
def q11EdgeS005G029082P04AtanDown : Rat := ((6540250347 : Rat) / 549755813888)
def q11EdgeS005G029082P04AtanUp : Rat := ((13080500695 : Rat) / 1099511627776)
def q11EdgeS005G029082P04AtanIndex : Nat := 3
theorem q11EdgeS005G029082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G029082P04AtanArgument = q11EdgeS005G029082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS005G029082P04AtanArgument = N3.frac (-1412738044789280989) (1086050648250000000) := by simp only [q11EdgeS005G029082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1086050648250000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-1412738044789280989 : Int) * 1 < (0 : Int) * 1086050648250000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G029082P04AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G029082P04AtanArgument) = N3.frac (1412738044789280989) (1086050648250000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-1412738044789280989) (1086050648250000000))
  have hBridge8 : q11EdgeS005G029082P04AtanMagnitude = N3.frac (1412738044789280989) (1086050648250000000) := by simp only [q11EdgeS005G029082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (1086050648250000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1086050648250000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1412738044789280989 : Int) * 1086050648250000000 = (1412738044789280989 : Int) * 1086050648250000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G029082P04AtanArgument) = q11EdgeS005G029082P04AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G029082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS005G029082P04AtanMagnitude = q11EdgeS005G029082P04AtanReduced := by
  have hBridge1 : q11EdgeS005G029082P04AtanMagnitude = N3.frac (1412738044789280989) (1086050648250000000) := by simp only [q11EdgeS005G029082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1086050648250000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 1086050648250000000 < (1412738044789280989 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G029082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1086050648250000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1412738044789280989 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1412738044789280989 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 1086050648250000000 * (1412738044789280989 : Int) = (1086050648250000000 : Int) * 1 * (1412738044789280989 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G029082P04AtanMagnitude) = N3.frac (1086050648250000000) (1412738044789280989) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G029082P04AtanReduced = N3.frac (1086050648250000000) (1412738044789280989) := by simp only [q11EdgeS005G029082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (1412738044789280989 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1412738044789280989 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1086050648250000000 : Int) * 1412738044789280989 = (1086050648250000000 : Int) * 1412738044789280989 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G029082P04AtanMagnitude) = q11EdgeS005G029082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G029082P04AtanIndex_exact : atIdx q11EdgeS005G029082P04AtanReduced = q11EdgeS005G029082P04AtanIndex := by
  have hBridge1 : q11EdgeS005G029082P04AtanReduced = N3.frac (1086050648250000000) (1412738044789280989) := by simp only [q11EdgeS005G029082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (1412738044789280989 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 1412738044789280989 ≤ (1086050648250000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G029082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (1412738044789280989 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 1412738044789280989 ≤ (1086050648250000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G029082P04AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (1412738044789280989 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 1412738044789280989 ≤ (1086050648250000000 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G029082P04AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G029082P04AtanIndex]
theorem q11EdgeS005G029082P04AtanRatio_exact : (q11EdgeS005G029082P04AtanReduced - (q11EdgeS005G029082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS005G029082P04AtanReduced * ((q11EdgeS005G029082P04AtanIndex : Rat) / 4)) = q11EdgeS005G029082P04AtanRatio := by
  have hBridge1 : q11EdgeS005G029082P04AtanReduced = N3.frac (1086050648250000000) (1412738044789280989) := by simp only [q11EdgeS005G029082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G029082P04AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G029082P04AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G029082P04AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G029082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1412738044789280989 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5650952179157123956 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((1086050648250000000 : Int) * 4 - (3 : Int) * 1412738044789280989) * (5650952179157123956 : Int) = (105988458632157033 : Int) * 1412738044789280989 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G029082P04AtanReduced - ((q11EdgeS005G029082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (105988458632157033) (5650952179157123956) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1412738044789280989 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1412738044789280989 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1086050648250000000 : Int) * (3 : Int) * (1412738044789280989 : Int) = (814537986187500000 : Int) * 1412738044789280989 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G029082P04AtanReduced * ((q11EdgeS005G029082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (814537986187500000) (1412738044789280989) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1412738044789280989 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1412738044789280989 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1412738044789280989 + (814537986187500000 : Int) * 1) * (1412738044789280989 : Int) = (2227276030976780989 : Int) * 1 * 1412738044789280989 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G029082P04AtanReduced * ((q11EdgeS005G029082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2227276030976780989) (1412738044789280989) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5650952179157123956 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1412738044789280989 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8909104123907123956 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2227276030976780989 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (105988458632157033 : Int) * 1412738044789280989 * (8909104123907123956 : Int) = (105988458632157033 : Int) * 5650952179157123956 * (2227276030976780989 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G029082P04AtanReduced - ((q11EdgeS005G029082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G029082P04AtanReduced * ((q11EdgeS005G029082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (105988458632157033) (8909104123907123956) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G029082P04AtanRatio = N3.frac (105988458632157033) (8909104123907123956) := by simp only [q11EdgeS005G029082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (8909104123907123956 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (8909104123907123956 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (105988458632157033 : Int) * 8909104123907123956 = (105988458632157033 : Int) * 8909104123907123956 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G029082P04AtanReduced - ((q11EdgeS005G029082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G029082P04AtanReduced * ((q11EdgeS005G029082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G029082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G029082P04AtanDown_exact : rdn q11EdgeS005G029082P04AtanRatio = q11EdgeS005G029082P04AtanDown := by
  have hBridge1 : q11EdgeS005G029082P04AtanRatio = N3.frac (105988458632157033) (8909104123907123956) := by simp only [q11EdgeS005G029082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (8909104123907123956 : Nat) := by decide +kernel
  have hInt3 : (13080500694 : Int) * 8909104123907123956 ≤ (105988458632157033 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (105988458632157033 : Int) * 1099511627776 < ((13080500694 : Int)+1) * 8909104123907123956 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G029082P04AtanRatio) = N3.frac (13080500694) 1099511627776 := root129_rdn_cert (13080500694 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G029082P04AtanDown = N3.frac (6540250347) (549755813888) := by simp only [q11EdgeS005G029082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (13080500694 : Int) * 549755813888 = (6540250347 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G029082P04AtanRatio) = q11EdgeS005G029082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G029082P04AtanUp_exact : rup q11EdgeS005G029082P04AtanRatio = q11EdgeS005G029082P04AtanUp := by
  have hBridge1 : q11EdgeS005G029082P04AtanRatio = N3.frac (105988458632157033) (8909104123907123956) := by simp only [q11EdgeS005G029082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (8909104123907123956 : Nat) := by decide +kernel
  have hInt3 : ((13080500695 : Int)-1) * 8909104123907123956 < (105988458632157033 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (105988458632157033 : Int) * 1099511627776 ≤ (13080500695 : Int) * 8909104123907123956 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G029082P04AtanRatio) = N3.frac (13080500695) 1099511627776 := root129_rup_cert (13080500695 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G029082P04AtanUp = N3.frac (13080500695) (1099511627776) := by simp only [q11EdgeS005G029082P04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (13080500695 : Int) * 1099511627776 = (13080500695 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G029082P04AtanRatio) = q11EdgeS005G029082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G029082P04AtanH0 : Rat := ((970819634312504094954999457310737943545300872078339081370680227806465561470572684198368572690256877225477849871825292693 : Rat) / (385 * 2 ^ 390))
def q11EdgeS005G029082P04AtanH1 : Rat := ((3212051496300906609517361453153032798666358979066629513463370822032196177878574945983476266133449 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS005G029082P04AtanH2 : Rat := ((2125523001263826849913020170675565452856535449689936827916097293976192293 : Rat) / (385 * 2 ^ 234))
def q11EdgeS005G029082P04AtanH3 : Rat := ((1004671782998494293761738357401763842663221807575 : Rat) / (77 * 2 ^ 156))
def q11EdgeS005G029082P04AtanH4 : Rat := ((3324161030068817327858303 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G029082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G029082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G029082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G029082P04AtanP1 : Rat := ((42774874601433620409 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G029082P04AtanP2 : Rat := ((1829689897168371026440006690277101327281 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G029082P04AtanP3 : Rat := ((78264755910887046520966258612552720731216128290751030077929 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G029082P04AtanP4 : Rat := ((3347765119800004141077949038169302289913917797163136496311824165360891874852961 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G029082P04AtanP5 : Rat := ((143200233194498578614373594867816382021542110328472426779583035954127198042475065655922078763681049 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G029082P04AtanP6 : Rat := ((6125372017790728886989264706845106243150357490450396312074173968050050633570253945954510769485724769200774039812929041 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G029082P04AtanH6_exact : hsum (-q11EdgeS005G029082P04AtanDown ^ 2) 6 0 = q11EdgeS005G029082P04AtanH6 := by
  have hBridge1 : q11EdgeS005G029082P04AtanDown = N3.frac (6540250347) (549755813888) := by simp only [q11EdgeS005G029082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6540250347 : Int) * (6540250347 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (42774874601433620409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G029082P04AtanDown * q11EdgeS005G029082P04AtanDown) = N3.frac (42774874601433620409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P04AtanDown ^ 2) = (q11EdgeS005G029082P04AtanDown * q11EdgeS005G029082P04AtanDown) := pow_two q11EdgeS005G029082P04AtanDown
  have hBridge8 : (q11EdgeS005G029082P04AtanDown ^ 2) = N3.frac (42774874601433620409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082P04AtanDown ^ 2)) = N3.frac (-42774874601433620409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (42774874601433620409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082P04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G029082P04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G029082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G029082P04AtanH5_exact : hsum (-q11EdgeS005G029082P04AtanDown ^ 2) 5 1 = q11EdgeS005G029082P04AtanH5 := by
  have hBridge1 : q11EdgeS005G029082P04AtanDown = N3.frac (6540250347) (549755813888) := by simp only [q11EdgeS005G029082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6540250347 : Int) * (6540250347 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (42774874601433620409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G029082P04AtanDown * q11EdgeS005G029082P04AtanDown) = N3.frac (42774874601433620409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P04AtanDown ^ 2) = (q11EdgeS005G029082P04AtanDown * q11EdgeS005G029082P04AtanDown) := pow_two q11EdgeS005G029082P04AtanDown
  have hBridge8 : (q11EdgeS005G029082P04AtanDown ^ 2) = N3.frac (42774874601433620409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082P04AtanDown ^ 2)) = N3.frac (-42774874601433620409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (42774874601433620409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082P04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G029082P04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G029082P04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G029082P04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-42774874601433620409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G029082P04AtanDown ^ 2)) * q11EdgeS005G029082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G029082P04AtanDown ^ 2)) * q11EdgeS005G029082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G029082P04AtanDown ^ 2)) * q11EdgeS005G029082P04AtanH6)) = q11EdgeS005G029082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G029082P04AtanDown ^ 2) 5 0 q11EdgeS005G029082P04AtanH6 q11EdgeS005G029082P04AtanH5 q11EdgeS005G029082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f973f1595f4c869f : q11EdgeS005G029082P04AtanH4 = N3.frac (3324161030068817327858303) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G029082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P04AtanH4_exact : hsum (-q11EdgeS005G029082P04AtanDown ^ 2) 4 2 = q11EdgeS005G029082P04AtanH4 := by
  have hBridge1 : q11EdgeS005G029082P04AtanDown = N3.frac (6540250347) (549755813888) := by simp only [q11EdgeS005G029082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6540250347 : Int) * (6540250347 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (42774874601433620409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G029082P04AtanDown * q11EdgeS005G029082P04AtanDown) = N3.frac (42774874601433620409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P04AtanDown ^ 2) = (q11EdgeS005G029082P04AtanDown * q11EdgeS005G029082P04AtanDown) := pow_two q11EdgeS005G029082P04AtanDown
  have hBridge8 : (q11EdgeS005G029082P04AtanDown ^ 2) = N3.frac (42774874601433620409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082P04AtanDown ^ 2)) = N3.frac (-42774874601433620409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (42774874601433620409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082P04AtanH4 = N3.frac (3324161030068817327858303) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f973f1595f4c869f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G029082P04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G029082P04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-42774874601433620409 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-42774874601433620409 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G029082P04AtanDown ^ 2)) * q11EdgeS005G029082P04AtanH5) = N3.frac (-42774874601433620409) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-42774874601433620409 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324161030068817327858303 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G029082P04AtanDown ^ 2)) * q11EdgeS005G029082P04AtanH5)) = N3.frac (3324161030068817327858303) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324161030068817327858303 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324161030068817327858303 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G029082P04AtanDown ^ 2)) * q11EdgeS005G029082P04AtanH5)) = q11EdgeS005G029082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G029082P04AtanDown ^ 2) 4 1 q11EdgeS005G029082P04AtanH5 q11EdgeS005G029082P04AtanH4 q11EdgeS005G029082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6d34f07ef3d37380 : q11EdgeS005G029082P04AtanH3 = N3.frac (1004671782998494293761738357401763842663221807575) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G029082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P04AtanH3_exact : hsum (-q11EdgeS005G029082P04AtanDown ^ 2) 3 3 = q11EdgeS005G029082P04AtanH3 := by
  have hBridge1 : q11EdgeS005G029082P04AtanDown = N3.frac (6540250347) (549755813888) := by simp only [q11EdgeS005G029082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6540250347 : Int) * (6540250347 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (42774874601433620409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G029082P04AtanDown * q11EdgeS005G029082P04AtanDown) = N3.frac (42774874601433620409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P04AtanDown ^ 2) = (q11EdgeS005G029082P04AtanDown * q11EdgeS005G029082P04AtanDown) := pow_two q11EdgeS005G029082P04AtanDown
  have hBridge8 : (q11EdgeS005G029082P04AtanDown ^ 2) = N3.frac (42774874601433620409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082P04AtanDown ^ 2)) = N3.frac (-42774874601433620409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (42774874601433620409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082P04AtanH3 = N3.frac (1004671782998494293761738357401763842663221807575) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6d34f07ef3d37380
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G029082P04AtanH4 = N3.frac (3324161030068817327858303) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f973f1595f4c869f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-42774874601433620409 : Int) * (3324161030068817327858303 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-15798952357351786184995012954390478604545103 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G029082P04AtanDown ^ 2)) * q11EdgeS005G029082P04AtanH4) = N3.frac (-15798952357351786184995012954390478604545103) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-15798952357351786184995012954390478604545103 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1004671782998494293761738357401763842663221807575 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G029082P04AtanDown ^ 2)) * q11EdgeS005G029082P04AtanH4)) = N3.frac (1004671782998494293761738357401763842663221807575) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1004671782998494293761738357401763842663221807575 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1004671782998494293761738357401763842663221807575 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G029082P04AtanDown ^ 2)) * q11EdgeS005G029082P04AtanH4)) = q11EdgeS005G029082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G029082P04AtanDown ^ 2) 3 2 q11EdgeS005G029082P04AtanH4 q11EdgeS005G029082P04AtanH3 q11EdgeS005G029082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6010195c7fcb77a8 : q11EdgeS005G029082P04AtanH2 = N3.frac (2125523001263826849913020170675565452856535449689936827916097293976192293) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G029082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P04AtanH2_exact : hsum (-q11EdgeS005G029082P04AtanDown ^ 2) 2 4 = q11EdgeS005G029082P04AtanH2 := by
  have hBridge1 : q11EdgeS005G029082P04AtanDown = N3.frac (6540250347) (549755813888) := by simp only [q11EdgeS005G029082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6540250347 : Int) * (6540250347 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (42774874601433620409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G029082P04AtanDown * q11EdgeS005G029082P04AtanDown) = N3.frac (42774874601433620409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P04AtanDown ^ 2) = (q11EdgeS005G029082P04AtanDown * q11EdgeS005G029082P04AtanDown) := pow_two q11EdgeS005G029082P04AtanDown
  have hBridge8 : (q11EdgeS005G029082P04AtanDown ^ 2) = N3.frac (42774874601433620409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082P04AtanDown ^ 2)) = N3.frac (-42774874601433620409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (42774874601433620409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082P04AtanH2 = N3.frac (2125523001263826849913020170675565452856535449689936827916097293976192293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6010195c7fcb77a8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G029082P04AtanH3 = N3.frac (1004671782998494293761738357401763842663221807575) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6d34f07ef3d37380
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-42774874601433620409 : Int) * (1004671782998494293761738357401763842663221807575 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-42974709533359323376926981151677299681222747708446214792033390798175 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G029082P04AtanDown ^ 2)) * q11EdgeS005G029082P04AtanH3) = N3.frac (-42974709533359323376926981151677299681222747708446214792033390798175) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-42974709533359323376926981151677299681222747708446214792033390798175 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2125523001263826849913020170675565452856535449689936827916097293976192293 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G029082P04AtanDown ^ 2)) * q11EdgeS005G029082P04AtanH3)) = N3.frac (2125523001263826849913020170675565452856535449689936827916097293976192293) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2125523001263826849913020170675565452856535449689936827916097293976192293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2125523001263826849913020170675565452856535449689936827916097293976192293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G029082P04AtanDown ^ 2)) * q11EdgeS005G029082P04AtanH3)) = q11EdgeS005G029082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G029082P04AtanDown ^ 2) 2 3 q11EdgeS005G029082P04AtanH3 q11EdgeS005G029082P04AtanH2 q11EdgeS005G029082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_59b349e2aa3fe84a : q11EdgeS005G029082P04AtanH1 = N3.frac (3212051496300906609517361453153032798666358979066629513463370822032196177878574945983476266133449) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G029082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P04AtanH1_exact : hsum (-q11EdgeS005G029082P04AtanDown ^ 2) 1 5 = q11EdgeS005G029082P04AtanH1 := by
  have hBridge1 : q11EdgeS005G029082P04AtanDown = N3.frac (6540250347) (549755813888) := by simp only [q11EdgeS005G029082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6540250347 : Int) * (6540250347 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (42774874601433620409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G029082P04AtanDown * q11EdgeS005G029082P04AtanDown) = N3.frac (42774874601433620409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P04AtanDown ^ 2) = (q11EdgeS005G029082P04AtanDown * q11EdgeS005G029082P04AtanDown) := pow_two q11EdgeS005G029082P04AtanDown
  have hBridge8 : (q11EdgeS005G029082P04AtanDown ^ 2) = N3.frac (42774874601433620409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082P04AtanDown ^ 2)) = N3.frac (-42774874601433620409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (42774874601433620409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082P04AtanH1 = N3.frac (3212051496300906609517361453153032798666358979066629513463370822032196177878574945983476266133449) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_59b349e2aa3fe84a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G029082P04AtanH2 = N3.frac (2125523001263826849913020170675565452856535449689936827916097293976192293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6010195c7fcb77a8
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-42774874601433620409 : Int) * (2125523001263826849913020170675565452856535449689936827916097293976192293 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-90918979841523028175553213673395395121539669601772113265740327229652198738835399831353307837 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G029082P04AtanDown ^ 2)) * q11EdgeS005G029082P04AtanH2) = N3.frac (-90918979841523028175553213673395395121539669601772113265740327229652198738835399831353307837) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-90918979841523028175553213673395395121539669601772113265740327229652198738835399831353307837 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3212051496300906609517361453153032798666358979066629513463370822032196177878574945983476266133449 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G029082P04AtanDown ^ 2)) * q11EdgeS005G029082P04AtanH2)) = N3.frac (3212051496300906609517361453153032798666358979066629513463370822032196177878574945983476266133449) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3212051496300906609517361453153032798666358979066629513463370822032196177878574945983476266133449 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3212051496300906609517361453153032798666358979066629513463370822032196177878574945983476266133449 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G029082P04AtanDown ^ 2)) * q11EdgeS005G029082P04AtanH2)) = q11EdgeS005G029082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G029082P04AtanDown ^ 2) 1 4 q11EdgeS005G029082P04AtanH2 q11EdgeS005G029082P04AtanH1 q11EdgeS005G029082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_43f545cccf72f4a9 : q11EdgeS005G029082P04AtanH0 = N3.frac (970819634312504094954999457310737943545300872078339081370680227806465561470572684198368572690256877225477849871825292693) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G029082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P04AtanH0_exact : hsum (-q11EdgeS005G029082P04AtanDown ^ 2) 0 6 = q11EdgeS005G029082P04AtanH0 := by
  have hBridge1 : q11EdgeS005G029082P04AtanDown = N3.frac (6540250347) (549755813888) := by simp only [q11EdgeS005G029082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6540250347 : Int) * (6540250347 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (42774874601433620409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G029082P04AtanDown * q11EdgeS005G029082P04AtanDown) = N3.frac (42774874601433620409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P04AtanDown ^ 2) = (q11EdgeS005G029082P04AtanDown * q11EdgeS005G029082P04AtanDown) := pow_two q11EdgeS005G029082P04AtanDown
  have hBridge8 : (q11EdgeS005G029082P04AtanDown ^ 2) = N3.frac (42774874601433620409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082P04AtanDown ^ 2)) = N3.frac (-42774874601433620409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (42774874601433620409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082P04AtanH0 = N3.frac (970819634312504094954999457310737943545300872078339081370680227806465561470572684198368572690256877225477849871825292693) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_43f545cccf72f4a9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G029082P04AtanH1 = N3.frac (3212051496300906609517361453153032798666358979066629513463370822032196177878574945983476266133449) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_59b349e2aa3fe84a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-42774874601433620409 : Int) * (3212051496300906609517361453153032798666358979066629513463370822032196177878574945983476266133449 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-45798366655872835556090756800700611863903545929524527565721674149022979118585266878947830107444163997463809334653547 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G029082P04AtanDown ^ 2)) * q11EdgeS005G029082P04AtanH1) = N3.frac (-45798366655872835556090756800700611863903545929524527565721674149022979118585266878947830107444163997463809334653547) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-45798366655872835556090756800700611863903545929524527565721674149022979118585266878947830107444163997463809334653547 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970819634312504094954999457310737943545300872078339081370680227806465561470572684198368572690256877225477849871825292693 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G029082P04AtanDown ^ 2)) * q11EdgeS005G029082P04AtanH1)) = N3.frac (970819634312504094954999457310737943545300872078339081370680227806465561470572684198368572690256877225477849871825292693) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970819634312504094954999457310737943545300872078339081370680227806465561470572684198368572690256877225477849871825292693 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970819634312504094954999457310737943545300872078339081370680227806465561470572684198368572690256877225477849871825292693 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G029082P04AtanDown ^ 2)) * q11EdgeS005G029082P04AtanH1)) = q11EdgeS005G029082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G029082P04AtanDown ^ 2) 0 5 q11EdgeS005G029082P04AtanH1 q11EdgeS005G029082P04AtanH0 q11EdgeS005G029082P04AtanH1_exact hBridge33
theorem q11EdgeS005G029082P04AtanP0_exact : (q11EdgeS005G029082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G029082P04AtanP0 := by
  have hBridge1 : q11EdgeS005G029082P04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G029082P04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G029082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b69792e21de4745d : q11EdgeS005G029082P04AtanP1 = N3.frac (42774874601433620409) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G029082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P04AtanP1_exact : (q11EdgeS005G029082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G029082P04AtanP1 := by
  have hBridge1 : q11EdgeS005G029082P04AtanP1 = N3.frac (42774874601433620409) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b69792e21de4745d
  have hBridge2 : q11EdgeS005G029082P04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G029082P04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082P04AtanDown = N3.frac (6540250347) (549755813888) := by simp only [q11EdgeS005G029082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6540250347 : Int) * (6540250347 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (42774874601433620409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G029082P04AtanDown * q11EdgeS005G029082P04AtanDown) = N3.frac (42774874601433620409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P04AtanDown ^ 2) = (q11EdgeS005G029082P04AtanDown * q11EdgeS005G029082P04AtanDown) := pow_two q11EdgeS005G029082P04AtanDown
  have hBridge10 : (q11EdgeS005G029082P04AtanDown ^ 2) = N3.frac (42774874601433620409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (42774874601433620409 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (42774874601433620409 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G029082P04AtanP0 * (q11EdgeS005G029082P04AtanDown ^ 2)) = N3.frac (42774874601433620409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (42774874601433620409 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (42774874601433620409 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082P04AtanP0 * (q11EdgeS005G029082P04AtanDown ^ 2)) = q11EdgeS005G029082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P04AtanDown ^ 2) 0 q11EdgeS005G029082P04AtanP0 q11EdgeS005G029082P04AtanP1 q11EdgeS005G029082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a243416550f58e0c : q11EdgeS005G029082P04AtanP2 = N3.frac (1829689897168371026440006690277101327281) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G029082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P04AtanP2_exact : (q11EdgeS005G029082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G029082P04AtanP2 := by
  have hBridge1 : q11EdgeS005G029082P04AtanP2 = N3.frac (1829689897168371026440006690277101327281) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a243416550f58e0c
  have hBridge2 : q11EdgeS005G029082P04AtanP1 = N3.frac (42774874601433620409) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b69792e21de4745d
  have hBridge3 : q11EdgeS005G029082P04AtanDown = N3.frac (6540250347) (549755813888) := by simp only [q11EdgeS005G029082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6540250347 : Int) * (6540250347 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (42774874601433620409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G029082P04AtanDown * q11EdgeS005G029082P04AtanDown) = N3.frac (42774874601433620409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P04AtanDown ^ 2) = (q11EdgeS005G029082P04AtanDown * q11EdgeS005G029082P04AtanDown) := pow_two q11EdgeS005G029082P04AtanDown
  have hBridge10 : (q11EdgeS005G029082P04AtanDown ^ 2) = N3.frac (42774874601433620409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (42774874601433620409 : Int) * (42774874601433620409 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1829689897168371026440006690277101327281 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G029082P04AtanP1 * (q11EdgeS005G029082P04AtanDown ^ 2)) = N3.frac (1829689897168371026440006690277101327281) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1829689897168371026440006690277101327281 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1829689897168371026440006690277101327281 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082P04AtanP1 * (q11EdgeS005G029082P04AtanDown ^ 2)) = q11EdgeS005G029082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P04AtanDown ^ 2) 1 q11EdgeS005G029082P04AtanP1 q11EdgeS005G029082P04AtanP2 q11EdgeS005G029082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ca381267bbf8fa9e : q11EdgeS005G029082P04AtanP3 = N3.frac (78264755910887046520966258612552720731216128290751030077929) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G029082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P04AtanP3_exact : (q11EdgeS005G029082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G029082P04AtanP3 := by
  have hBridge1 : q11EdgeS005G029082P04AtanP3 = N3.frac (78264755910887046520966258612552720731216128290751030077929) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ca381267bbf8fa9e
  have hBridge2 : q11EdgeS005G029082P04AtanP2 = N3.frac (1829689897168371026440006690277101327281) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a243416550f58e0c
  have hBridge3 : q11EdgeS005G029082P04AtanDown = N3.frac (6540250347) (549755813888) := by simp only [q11EdgeS005G029082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6540250347 : Int) * (6540250347 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (42774874601433620409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G029082P04AtanDown * q11EdgeS005G029082P04AtanDown) = N3.frac (42774874601433620409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P04AtanDown ^ 2) = (q11EdgeS005G029082P04AtanDown * q11EdgeS005G029082P04AtanDown) := pow_two q11EdgeS005G029082P04AtanDown
  have hBridge10 : (q11EdgeS005G029082P04AtanDown ^ 2) = N3.frac (42774874601433620409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1829689897168371026440006690277101327281 : Int) * (42774874601433620409 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (78264755910887046520966258612552720731216128290751030077929 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G029082P04AtanP2 * (q11EdgeS005G029082P04AtanDown ^ 2)) = N3.frac (78264755910887046520966258612552720731216128290751030077929) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (78264755910887046520966258612552720731216128290751030077929 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (78264755910887046520966258612552720731216128290751030077929 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082P04AtanP2 * (q11EdgeS005G029082P04AtanDown ^ 2)) = q11EdgeS005G029082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P04AtanDown ^ 2) 2 q11EdgeS005G029082P04AtanP2 q11EdgeS005G029082P04AtanP3 q11EdgeS005G029082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_8e6d5db43c6e7c36 : q11EdgeS005G029082P04AtanP4 = N3.frac (3347765119800004141077949038169302289913917797163136496311824165360891874852961) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G029082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P04AtanP4_exact : (q11EdgeS005G029082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G029082P04AtanP4 := by
  have hBridge1 : q11EdgeS005G029082P04AtanP4 = N3.frac (3347765119800004141077949038169302289913917797163136496311824165360891874852961) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8e6d5db43c6e7c36
  have hBridge2 : q11EdgeS005G029082P04AtanP3 = N3.frac (78264755910887046520966258612552720731216128290751030077929) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ca381267bbf8fa9e
  have hBridge3 : q11EdgeS005G029082P04AtanDown = N3.frac (6540250347) (549755813888) := by simp only [q11EdgeS005G029082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6540250347 : Int) * (6540250347 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (42774874601433620409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G029082P04AtanDown * q11EdgeS005G029082P04AtanDown) = N3.frac (42774874601433620409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P04AtanDown ^ 2) = (q11EdgeS005G029082P04AtanDown * q11EdgeS005G029082P04AtanDown) := pow_two q11EdgeS005G029082P04AtanDown
  have hBridge10 : (q11EdgeS005G029082P04AtanDown ^ 2) = N3.frac (42774874601433620409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (78264755910887046520966258612552720731216128290751030077929 : Int) * (42774874601433620409 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (3347765119800004141077949038169302289913917797163136496311824165360891874852961 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G029082P04AtanP3 * (q11EdgeS005G029082P04AtanDown ^ 2)) = N3.frac (3347765119800004141077949038169302289913917797163136496311824165360891874852961) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3347765119800004141077949038169302289913917797163136496311824165360891874852961 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (3347765119800004141077949038169302289913917797163136496311824165360891874852961 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082P04AtanP3 * (q11EdgeS005G029082P04AtanDown ^ 2)) = q11EdgeS005G029082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P04AtanDown ^ 2) 3 q11EdgeS005G029082P04AtanP3 q11EdgeS005G029082P04AtanP4 q11EdgeS005G029082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a2727d59b1218539 : q11EdgeS005G029082P04AtanP5 = N3.frac (143200233194498578614373594867816382021542110328472426779583035954127198042475065655922078763681049) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G029082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P04AtanP5_exact : (q11EdgeS005G029082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G029082P04AtanP5 := by
  have hBridge1 : q11EdgeS005G029082P04AtanP5 = N3.frac (143200233194498578614373594867816382021542110328472426779583035954127198042475065655922078763681049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a2727d59b1218539
  have hBridge2 : q11EdgeS005G029082P04AtanP4 = N3.frac (3347765119800004141077949038169302289913917797163136496311824165360891874852961) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8e6d5db43c6e7c36
  have hBridge3 : q11EdgeS005G029082P04AtanDown = N3.frac (6540250347) (549755813888) := by simp only [q11EdgeS005G029082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6540250347 : Int) * (6540250347 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (42774874601433620409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G029082P04AtanDown * q11EdgeS005G029082P04AtanDown) = N3.frac (42774874601433620409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P04AtanDown ^ 2) = (q11EdgeS005G029082P04AtanDown * q11EdgeS005G029082P04AtanDown) := pow_two q11EdgeS005G029082P04AtanDown
  have hBridge10 : (q11EdgeS005G029082P04AtanDown ^ 2) = N3.frac (42774874601433620409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3347765119800004141077949038169302289913917797163136496311824165360891874852961 : Int) * (42774874601433620409 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (143200233194498578614373594867816382021542110328472426779583035954127198042475065655922078763681049 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G029082P04AtanP4 * (q11EdgeS005G029082P04AtanDown ^ 2)) = N3.frac (143200233194498578614373594867816382021542110328472426779583035954127198042475065655922078763681049) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (143200233194498578614373594867816382021542110328472426779583035954127198042475065655922078763681049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (143200233194498578614373594867816382021542110328472426779583035954127198042475065655922078763681049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082P04AtanP4 * (q11EdgeS005G029082P04AtanDown ^ 2)) = q11EdgeS005G029082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P04AtanDown ^ 2) 4 q11EdgeS005G029082P04AtanP4 q11EdgeS005G029082P04AtanP5 q11EdgeS005G029082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_725760ec4b0977ac : q11EdgeS005G029082P04AtanP6 = N3.frac (6125372017790728886989264706845106243150357490450396312074173968050050633570253945954510769485724769200774039812929041) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G029082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P04AtanP6_exact : (q11EdgeS005G029082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G029082P04AtanP6 := by
  have hBridge1 : q11EdgeS005G029082P04AtanP6 = N3.frac (6125372017790728886989264706845106243150357490450396312074173968050050633570253945954510769485724769200774039812929041) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_725760ec4b0977ac
  have hBridge2 : q11EdgeS005G029082P04AtanP5 = N3.frac (143200233194498578614373594867816382021542110328472426779583035954127198042475065655922078763681049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a2727d59b1218539
  have hBridge3 : q11EdgeS005G029082P04AtanDown = N3.frac (6540250347) (549755813888) := by simp only [q11EdgeS005G029082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6540250347 : Int) * (6540250347 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (42774874601433620409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G029082P04AtanDown * q11EdgeS005G029082P04AtanDown) = N3.frac (42774874601433620409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P04AtanDown ^ 2) = (q11EdgeS005G029082P04AtanDown * q11EdgeS005G029082P04AtanDown) := pow_two q11EdgeS005G029082P04AtanDown
  have hBridge10 : (q11EdgeS005G029082P04AtanDown ^ 2) = N3.frac (42774874601433620409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (143200233194498578614373594867816382021542110328472426779583035954127198042475065655922078763681049 : Int) * (42774874601433620409 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (6125372017790728886989264706845106243150357490450396312074173968050050633570253945954510769485724769200774039812929041 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G029082P04AtanP5 * (q11EdgeS005G029082P04AtanDown ^ 2)) = N3.frac (6125372017790728886989264706845106243150357490450396312074173968050050633570253945954510769485724769200774039812929041) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6125372017790728886989264706845106243150357490450396312074173968050050633570253945954510769485724769200774039812929041 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (6125372017790728886989264706845106243150357490450396312074173968050050633570253945954510769485724769200774039812929041 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082P04AtanP5 * (q11EdgeS005G029082P04AtanDown ^ 2)) = q11EdgeS005G029082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P04AtanDown ^ 2) 5 q11EdgeS005G029082P04AtanP5 q11EdgeS005G029082P04AtanP6 q11EdgeS005G029082P04AtanP5_exact hBridge19
def q11EdgeS005G029082P04AtanSeries : QI := ⟨((24946862752763226684857728943781431513704228496461531735376572665398511116328751047722946172885391318558274704126759157340515617486510824367570318386604517 : Rat) / (5005 * 2 ^ 507)), ((24946862754670496154380652993999390478183786949740036201836020036712566664771909272800533904698864369885224712265063952355979207508219302834730362518033947 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS005G029082P04AtanShifted : QI := ⟨((131073998366185164527924418037084421471627820065960597460444154522781972744545094389892786051553600151065522241153378999554004166953468571461546975337269078169835149488853 : Rat) / (477313995361328125 * 2 ^ 507)), ((131073998366367055918879388302402390154115766414213288499275437799501169500448122306527793422229847152538698068187945119153595196630019299530709819743872457248288631917867 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS005G029082P04AtanPositive : QI := ⟨((183072228012491680653019600248289320687483528479611670239436887594821437300017123632716536380557253426436410791374949499040702973125461595205398198629268603725627922608853 : Rat) / (477313995361328125 * 2 ^ 507)), ((183072228012673572044974529009244508001527628052511708309325561828599077614963356706658742826612247751346523069342813366842209765378821292720430938605461606353392274214187 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS005G029082P04AtanValue : QI := ⟨((-1006491990923 : Rat) / 1099511627776), ((-1006491990921 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_96f2b70b81bd6359 : q11EdgeS005G029082P04AtanSeries.lo = N3.frac (24946862752763226684857728943781431513704228496461531735376572665398511116328751047722946172885391318558274704126759157340515617486510824367570318386604517) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G029082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c67f827e3d97e52e : q11EdgeS005G029082P04AtanSeries.hi = N3.frac (24946862754670496154380652993999390478183786949740036201836020036712566664771909272800533904698864369885224712265063952355979207508219302834730362518033947) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G029082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P04AtanSeries_exact : atser q11EdgeS005G029082P04AtanRatio = q11EdgeS005G029082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G029082P04AtanRatio q11EdgeS005G029082P04AtanDown q11EdgeS005G029082P04AtanUp q11EdgeS005G029082P04AtanH0 q11EdgeS005G029082P04AtanP6 q11EdgeS005G029082P04AtanSeries
    q11EdgeS005G029082P04AtanDown_exact q11EdgeS005G029082P04AtanUp_exact q11EdgeS005G029082P04AtanH0_exact q11EdgeS005G029082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082P04AtanDown = N3.frac (6540250347) (549755813888) := by simp only [q11EdgeS005G029082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G029082P04AtanUp = N3.frac (13080500695) (1099511627776) := by simp only [q11EdgeS005G029082P04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G029082P04AtanH0 = N3.frac (970819634312504094954999457310737943545300872078339081370680227806465561470572684198368572690256877225477849871825292693) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_43f545cccf72f4a9
  have hBridge7 : q11EdgeS005G029082P04AtanP6 = N3.frac (6125372017790728886989264706845106243150357490450396312074173968050050633570253945954510769485724769200774039812929041) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_725760ec4b0977ac
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 549755813888 ≤ (6540250347 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G029082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (6540250347 : Int) * (970819634312504094954999457310737943545300872078339081370680227806465561470572684198368572690256877225477849871825292693 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (6349403450186768013468356150061365522098220438829759788118252595537275437251462828117101474371347264793067904865019276058769814471 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G029082P04AtanDown * q11EdgeS005G029082P04AtanH0) = N3.frac (6349403450186768013468356150061365522098220438829759788118252595537275437251462828117101474371347264793067904865019276058769814471) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (6540250347 : Int) * (6125372017790728886989264706845106243150357490450396312074173968050050633570253945954510769485724769200774039812929041 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (40061466464859904776514462284218559382015991950092253666330636584277710569575423218907108306344248433311857326555100975486627227 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G029082P04AtanDown * q11EdgeS005G029082P04AtanP6) = N3.frac (40061466464859904776514462284218559382015991950092253666330636584277710569575423218907108306344248433311857326555100975486627227) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (40061466464859904776514462284218559382015991950092253666330636584277710569575423218907108306344248433311857326555100975486627227 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (40061466464859904776514462284218559382015991950092253666330636584277710569575423218907108306344248433311857326555100975486627227 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G029082P04AtanDown * q11EdgeS005G029082P04AtanP6) / (13 : Rat)) = N3.frac (40061466464859904776514462284218559382015991950092253666330636584277710569575423218907108306344248433311857326555100975486627227) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((6349403450186768013468356150061365522098220438829759788118252595537275437251462828117101474371347264793067904865019276058769814471 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (40061466464859904776514462284218559382015991950092253666330636584277710569575423218907108306344248433311857326555100975486627227 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (24946862752763226684857728943781431513704228496461531735376572665398511116328751047722946172885391318558274704126759157340515617486510824367570318386604517 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G029082P04AtanDown * q11EdgeS005G029082P04AtanH0) - ((q11EdgeS005G029082P04AtanDown * q11EdgeS005G029082P04AtanP6) / (13 : Rat))) = N3.frac (24946862752763226684857728943781431513704228496461531735376572665398511116328751047722946172885391318558274704126759157340515617486510824367570318386604517) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((6349403450186768013468356150061365522098220438829759788118252595537275437251462828117101474371347264793067904865019276058769814471 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (40061466464859904776514462284218559382015991950092253666330636584277710569575423218907108306344248433311857326555100975486627227 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (24946862752763226684857759791110609455830906412597490583667296817712312687364074122313116066722529891634153262600155042411809267616652271795321443089569307 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G029082P04AtanDown * q11EdgeS005G029082P04AtanH0) + ((q11EdgeS005G029082P04AtanDown * q11EdgeS005G029082P04AtanP6) / (13 : Rat))) = N3.frac (24946862752763226684857759791110609455830906412597490583667296817712312687364074122313116066722529891634153262600155042411809267616652271795321443089569307) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((13080500695 : Int) * 549755813888 - (6540250347 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge43 : (q11EdgeS005G029082P04AtanUp - q11EdgeS005G029082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((24946862752763226684857759791110609455830906412597490583667296817712312687364074122313116066722529891634153262600155042411809267616652271795321443089569307 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (24946862754670496154380652993999390478183786949740036201836020036712566664771909272800533904698864369885224712265063952355979207508219302834730362518033947 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G029082P04AtanDown * q11EdgeS005G029082P04AtanH0) + ((q11EdgeS005G029082P04AtanDown * q11EdgeS005G029082P04AtanP6) / (13 : Rat))) + (q11EdgeS005G029082P04AtanUp - q11EdgeS005G029082P04AtanDown)) = N3.frac (24946862754670496154380652993999390478183786949740036201836020036712566664771909272800533904698864369885224712265063952355979207508219302834730362518033947) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G029082P04AtanSeries.lo = N3.frac (24946862752763226684857728943781431513704228496461531735376572665398511116328751047722946172885391318558274704126759157340515617486510824367570318386604517) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_96f2b70b81bd6359
  have hBridge52 : q11EdgeS005G029082P04AtanSeries.hi = N3.frac (24946862754670496154380652993999390478183786949740036201836020036712566664771909272800533904698864369885224712265063952355979207508219302834730362518033947) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c67f827e3d97e52e
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (24946862752763226684857728943781431513704228496461531735376572665398511116328751047722946172885391318558274704126759157340515617486510824367570318386604517 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (24946862752763226684857728943781431513704228496461531735376572665398511116328751047722946172885391318558274704126759157340515617486510824367570318386604517 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G029082P04AtanDown * q11EdgeS005G029082P04AtanH0) - ((q11EdgeS005G029082P04AtanDown * q11EdgeS005G029082P04AtanP6) / (13 : Rat))) = q11EdgeS005G029082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (24946862754670496154380652993999390478183786949740036201836020036712566664771909272800533904698864369885224712265063952355979207508219302834730362518033947 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (24946862754670496154380652993999390478183786949740036201836020036712566664771909272800533904698864369885224712265063952355979207508219302834730362518033947 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G029082P04AtanDown * q11EdgeS005G029082P04AtanH0) + ((q11EdgeS005G029082P04AtanDown * q11EdgeS005G029082P04AtanP6) / (13 : Rat))) + (q11EdgeS005G029082P04AtanUp - q11EdgeS005G029082P04AtanDown)) = q11EdgeS005G029082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_6cb2447b06a16114 : q11EdgeS005G029082P04AtanShifted.lo = N3.frac (131073998366185164527924418037084421471627820065960597460444154522781972744545094389892786051553600151065522241153378999554004166953468571461546975337269078169835149488853) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G029082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4f2602a184318430 : q11EdgeS005G029082P04AtanShifted.hi = N3.frac (131073998366367055918879388302402390154115766414213288499275437799501169500448122306527793422229847152538698068187945119153595196630019299530709819743872457248288631917867) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G029082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P04AtanShifted_exact : atanS q11EdgeS005G029082P04AtanReduced = q11EdgeS005G029082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G029082P04AtanReduced q11EdgeS005G029082P04AtanRatio q11EdgeS005G029082P04AtanIndex q11EdgeS005G029082P04AtanSeries q11EdgeS005G029082P04AtanShifted
    q11EdgeS005G029082P04AtanIndex_exact q11EdgeS005G029082P04AtanRatio_exact q11EdgeS005G029082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G029082P04AtanSeries.lo = N3.frac (24946862752763226684857728943781431513704228496461531735376572665398511116328751047722946172885391318558274704126759157340515617486510824367570318386604517) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_96f2b70b81bd6359
  have hBridge9 : q11EdgeS005G029082P04AtanSeries.hi = N3.frac (24946862754670496154380652993999390478183786949740036201836020036712566664771909272800533904698864369885224712265063952355979207508219302834730362518033947) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c67f827e3d97e52e
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((643501108793284386802 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (24946862752763226684857728943781431513704228496461531735376572665398511116328751047722946172885391318558274704126759157340515617486510824367570318386604517 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (131073998366185164527924418037084421471627820065960597460444154522781972744545094389892786051553600151065522241153378999554004166953468571461546975337269078169835149488853 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G029082P04AtanSeries.lo) = N3.frac (131073998366185164527924418037084421471627820065960597460444154522781972744545094389892786051553600151065522241153378999554004166953468571461546975337269078169835149488853) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((643501108793284386803 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (24946862754670496154380652993999390478183786949740036201836020036712566664771909272800533904698864369885224712265063952355979207508219302834730362518033947 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (131073998366367055918879388302402390154115766414213288499275437799501169500448122306527793422229847152538698068187945119153595196630019299530709819743872457248288631917867 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G029082P04AtanSeries.hi) = N3.frac (131073998366367055918879388302402390154115766414213288499275437799501169500448122306527793422229847152538698068187945119153595196630019299530709819743872457248288631917867) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G029082P04AtanShifted.lo = N3.frac (131073998366185164527924418037084421471627820065960597460444154522781972744545094389892786051553600151065522241153378999554004166953468571461546975337269078169835149488853) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6cb2447b06a16114
  have hBridge21 : q11EdgeS005G029082P04AtanShifted.hi = N3.frac (131073998366367055918879388302402390154115766414213288499275437799501169500448122306527793422229847152538698068187945119153595196630019299530709819743872457248288631917867) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4f2602a184318430
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (131073998366185164527924418037084421471627820065960597460444154522781972744545094389892786051553600151065522241153378999554004166953468571461546975337269078169835149488853 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (131073998366185164527924418037084421471627820065960597460444154522781972744545094389892786051553600151065522241153378999554004166953468571461546975337269078169835149488853 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G029082P04AtanSeries.lo) = q11EdgeS005G029082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (131073998366367055918879388302402390154115766414213288499275437799501169500448122306527793422229847152538698068187945119153595196630019299530709819743872457248288631917867 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (131073998366367055918879388302402390154115766414213288499275437799501169500448122306527793422229847152538698068187945119153595196630019299530709819743872457248288631917867 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G029082P04AtanSeries.hi) = q11EdgeS005G029082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G029082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_3b094e4011c0f43d : q11EdgeS005G029082P04AtanPositive.lo = N3.frac (183072228012491680653019600248289320687483528479611670239436887594821437300017123632716536380557253426436410791374949499040702973125461595205398198629268603725627922608853) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G029082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_23ff18b07bcf7af2 : q11EdgeS005G029082P04AtanPositive.hi = N3.frac (183072228012673572044974529009244508001527628052511708309325561828599077614963356706658742826612247751346523069342813366842209765378821292720430938605461606353392274214187) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G029082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P04AtanPositive_exact : atanP q11EdgeS005G029082P04AtanMagnitude = q11EdgeS005G029082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G029082P04AtanMagnitude q11EdgeS005G029082P04AtanReduced q11EdgeS005G029082P04AtanShifted q11EdgeS005G029082P04AtanPositive
    q11EdgeS005G029082P04AtanReduced_exact q11EdgeS005G029082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082P04AtanMagnitude = N3.frac (1412738044789280989) (1086050648250000000) := by simp only [q11EdgeS005G029082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1086050648250000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 1086050648250000000 < (1412738044789280989 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G029082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G029082P04AtanShifted.lo = N3.frac (131073998366185164527924418037084421471627820065960597460444154522781972744545094389892786051553600151065522241153378999554004166953468571461546975337269078169835149488853) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6cb2447b06a16114
  have hBridge24 : q11EdgeS005G029082P04AtanShifted.hi = N3.frac (131073998366367055918879388302402390154115766414213288499275437799501169500448122306527793422229847152538698068187945119153595196630019299530709819743872457248288631917867) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4f2602a184318430
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (131073998366367055918879388302402390154115766414213288499275437799501169500448122306527793422229847152538698068187945119153595196630019299530709819743872457248288631917867 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (183072228012491680653019600248289320687483528479611670239436887594821437300017123632716536380557253426436410791374949499040702973125461595205398198629268603725627922608853 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G029082P04AtanShifted.hi) = N3.frac (183072228012491680653019600248289320687483528479611670239436887594821437300017123632716536380557253426436410791374949499040702973125461595205398198629268603725627922608853) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (131073998366185164527924418037084421471627820065960597460444154522781972744545094389892786051553600151065522241153378999554004166953468571461546975337269078169835149488853 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (183072228012673572044974529009244508001527628052511708309325561828599077614963356706658742826612247751346523069342813366842209765378821292720430938605461606353392274214187 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G029082P04AtanShifted.lo) = N3.frac (183072228012673572044974529009244508001527628052511708309325561828599077614963356706658742826612247751346523069342813366842209765378821292720430938605461606353392274214187) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G029082P04AtanPositive.lo = N3.frac (183072228012491680653019600248289320687483528479611670239436887594821437300017123632716536380557253426436410791374949499040702973125461595205398198629268603725627922608853) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3b094e4011c0f43d
  have hBridge46 : q11EdgeS005G029082P04AtanPositive.hi = N3.frac (183072228012673572044974529009244508001527628052511708309325561828599077614963356706658742826612247751346523069342813366842209765378821292720430938605461606353392274214187) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_23ff18b07bcf7af2
  have hInt47 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (183072228012491680653019600248289320687483528479611670239436887594821437300017123632716536380557253426436410791374949499040702973125461595205398198629268603725627922608853 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (183072228012491680653019600248289320687483528479611670239436887594821437300017123632716536380557253426436410791374949499040702973125461595205398198629268603725627922608853 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G029082P04AtanShifted.hi) = q11EdgeS005G029082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (183072228012673572044974529009244508001527628052511708309325561828599077614963356706658742826612247751346523069342813366842209765378821292720430938605461606353392274214187 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (183072228012673572044974529009244508001527628052511708309325561828599077614963356706658742826612247751346523069342813366842209765378821292720430938605461606353392274214187 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G029082P04AtanShifted.lo) = q11EdgeS005G029082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G029082P04AtanValue_exact : atanI q11EdgeS005G029082P04AtanArgument = q11EdgeS005G029082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G029082P04AtanArgument q11EdgeS005G029082P04AtanMagnitude q11EdgeS005G029082P04AtanPositive q11EdgeS005G029082P04AtanValue
    q11EdgeS005G029082P04AtanMagnitude_exact q11EdgeS005G029082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082P04AtanArgument = N3.frac (-1412738044789280989) (1086050648250000000) := by simp only [q11EdgeS005G029082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1086050648250000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-1412738044789280989 : Int) * 1 < (0 : Int) * 1086050648250000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G029082P04AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G029082P04AtanPositive.lo = N3.frac (183072228012491680653019600248289320687483528479611670239436887594821437300017123632716536380557253426436410791374949499040702973125461595205398198629268603725627922608853) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3b094e4011c0f43d
  have hBridge10 : q11EdgeS005G029082P04AtanPositive.hi = N3.frac (183072228012673572044974529009244508001527628052511708309325561828599077614963356706658742826612247751346523069342813366842209765378821292720430938605461606353392274214187) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_23ff18b07bcf7af2
  have hBridge11 : (-q11EdgeS005G029082P04AtanPositive.hi) = N3.frac (-183072228012673572044974529009244508001527628052511708309325561828599077614963356706658742826612247751346523069342813366842209765378821292720430938605461606353392274214187) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (183072228012673572044974529009244508001527628052511708309325561828599077614963356706658742826612247751346523069342813366842209765378821292720430938605461606353392274214187) (((477313995361328125 * 2 ^ 507 : Nat) : Int)))
  have hInt12 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : (-1006491990923 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) ≤ (-183072228012673572044974529009244508001527628052511708309325561828599077614963356706658742826612247751346523069342813366842209765378821292720430938605461606353392274214187 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 60693245730097077897596027061408634092422273319238543764136841611504662428636643706714555678576579922594825619444370216760611210346875785299375063181917079296700357541888 rfl
  have hInt14 : (-183072228012673572044974529009244508001527628052511708309325561828599077614963356706658742826612247751346523069342813366842209765378821292720430938605461606353392274214187 : Int) * 1099511627776 < ((-1006491990923 : Int)+1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 139298453397346648413634617868060772119055918092450168044504189849935152647112820980672734508082969717788326895917423672413367903571048924562798772082082920703299642458111 rfl
  have hBridge15 : (rdn (-q11EdgeS005G029082P04AtanPositive.hi)) = N3.frac (-1006491990923) 1099511627776 := root129_rdn_cert (-1006491990923 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G029082P04AtanPositive.lo) = N3.frac (-183072228012491680653019600248289320687483528479611670239436887594821437300017123632716536380557253426436410791374949499040702973125461595205398198629268603725627922608853) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (183072228012491680653019600248289320687483528479611670239436887594821437300017123632716536380557253426436410791374949499040702973125461595205398198629268603725627922608853) (((477313995361328125 * 2 ^ 507 : Nat) : Int)))
  have hInt17 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((-1006491990921 : Int)-1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) < (-183072228012491680653019600248289320687483528479611670239436887594821437300017123632716536380557253426436410791374949499040702973125461595205398198629268603725627922608853 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 60693247049459504370322178387552454728491317063215289842938674468838876402570757870294009288276805913581055808092583943598420116017581236594517034712144724622685421699071 rfl
  have hInt19 : (-183072228012491680653019600248289320687483528479611670239436887594821437300017123632716536380557253426436410791374949499040702973125461595205398198629268603725627922608853 : Int) * 1099511627776 ≤ (-1006491990921 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 139298452077984221940908466541916951482986874348473421965702356992600938673178706817093280898382743726802096707269209945575558997900343473267656800551855275377314578300928 rfl
  have hBridge20 : (rup (-q11EdgeS005G029082P04AtanPositive.lo)) = N3.frac (-1006491990921) 1099511627776 := root129_rup_cert (-1006491990921 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G029082P04AtanValue.lo = N3.frac (-1006491990923) (1099511627776) := by simp only [q11EdgeS005G029082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G029082P04AtanValue.hi = N3.frac (-1006491990921) (1099511627776) := by simp only [q11EdgeS005G029082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1006491990923 : Int) * 1099511627776 = (-1006491990923 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G029082P04AtanPositive.hi)) = q11EdgeS005G029082P04AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1006491990921 : Int) * 1099511627776 = (-1006491990921 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G029082P04AtanPositive.lo)) = q11EdgeS005G029082P04AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G029082P04 : EV := ⟨⟨((150609317425 : Rat) / 549755813888), ((150609317427 : Rat) / 549755813888)⟩, ⟨((-10567587249 : Rat) / 137438953472), ((-169081395981 : Rat) / 2199023255552)⟩, ⟨((-1006491990923 : Rat) / 1099511627776), ((-1006491990921 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G029082P04AtU_exact : edge q11EdgeS005G029082P04U q11EdgeS005G029082Y = q11EdgeS005G029082P04 := by
  refine q11Edge082_exact q11EdgeS005G029082P04U q11EdgeS005G029082Y q11EdgeS005G029082P04LogArgument q11EdgeS005G029082P04AtanArgument q11EdgeS005G029082P04LogValue q11EdgeS005G029082P04AtanValue q11EdgeS005G029082P04
    q11EdgeS005G029082P04LogArgument_exact q11EdgeS005G029082P04AtanArgument_exact q11EdgeS005G029082P04LogValue_exact q11EdgeS005G029082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082P04U = N3.frac (-1412738044789280989) (1924364635402445000) := by simp only [q11EdgeS005G029082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G029082Y = N3.frac (217210129650000) (384872927080489) := by simp only [q11EdgeS005G029082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (1924364635402445000 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-1412738044789280989 : Int) * 1 < (0 : Int) * 1924364635402445000 := by decide +kernel
  have hBridge19 : q11EdgeS005G029082P04U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (384872927080489 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 384872927080489 ≤ (217210129650000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G029082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G029082P04LogValue.lo = N3.frac (-10567587249) (68719476736) := by simp only [q11EdgeS005G029082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G029082P04LogValue.hi = N3.frac (-169081395981) (1099511627776) := by simp only [q11EdgeS005G029082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-10567587249 : Int) * (137438953472 : Int) = (-10567587249 : Int) * 2 * 68719476736 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P04LogValue.lo) = N3.frac (-10567587249) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-169081395981 : Int) * (2199023255552 : Int) = (-169081395981 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P04LogValue.hi) = N3.frac (-169081395981) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G029082P04AtanValue.lo = N3.frac (-1006491990923) (1099511627776) := by simp only [q11EdgeS005G029082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G029082P04AtanValue.hi = N3.frac (-1006491990921) (1099511627776) := by simp only [q11EdgeS005G029082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-169081395981 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2368104651533 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P04LogValue.hi) - (1 : Rat)) = N3.frac (-2368104651533) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (4231722585411822117600624640000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-1412738044789280989 : Int) * (-2368104651533 : Int) * (4231722585411822117600624640000 : Int) = (3345511535263132002869466606137 : Int) * 1924364635402445000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G029082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P04LogValue.hi) - (1 : Rat))) = N3.frac (3345511535263132002869466606137) (4231722585411822117600624640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (26448266158823888235003904 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (217210129650000 : Int) * (-1006491990923 : Int) * (26448266158823888235003904 : Int) = (-13663765990004465822934375 : Int) * 384872927080489 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G029082Y * q11EdgeS005G029082P04AtanValue.lo) = N3.frac (-13663765990004465822934375) (26448266158823888235003904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (4231722585411822117600624640000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (26448266158823888235003904 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (4231722585411822117600624640000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((3345511535263132002869466606137 : Int) * 26448266158823888235003904 + (-13663765990004465822934375 : Int) * 4231722585411822117600624640000) * (4231722585411822117600624640000 : Int) = (1159308976862417471199966606137 : Int) * 4231722585411822117600624640000 * 26448266158823888235003904 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G029082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G029082Y * q11EdgeS005G029082P04AtanValue.lo)) = N3.frac (1159308976862417471199966606137) (4231722585411822117600624640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-10567587249 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-148006540721 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P04LogValue.lo) - (1 : Rat)) = N3.frac (-148006540721) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (264482661588238882350039040000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-1412738044789280989 : Int) * (-148006540721 : Int) * (264482661588238882350039040000 : Int) = (209094470954210638562739653069 : Int) * 1924364635402445000 * 137438953472 := by decide +kernel
  have hBridge67 : (q11EdgeS005G029082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P04LogValue.lo) - (1 : Rat))) = N3.frac (209094470954210638562739653069) (264482661588238882350039040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (26448266158823888235003904 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (217210129650000 : Int) * (-1006491990921 : Int) * (26448266158823888235003904 : Int) = (-13663765989977314556728125 : Int) * 384872927080489 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G029082Y * q11EdgeS005G029082P04AtanValue.hi) = N3.frac (-13663765989977314556728125) (26448266158823888235003904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (264482661588238882350039040000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (26448266158823888235003904 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (264482661588238882350039040000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((209094470954210638562739653069 : Int) * 26448266158823888235003904 + (-13663765989977314556728125 : Int) * 264482661588238882350039040000) * (264482661588238882350039040000 : Int) = (72456811054437492995458403069 : Int) * 264482661588238882350039040000 * 26448266158823888235003904 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G029082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G029082Y * q11EdgeS005G029082P04AtanValue.hi)) = N3.frac (72456811054437492995458403069) (264482661588238882350039040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (4231722585411822117600624640000 : Nat) := by decide +kernel
  have hInt79 : (301218634850 : Int) * 4231722585411822117600624640000 ≤ (1159308976862417471199966606137 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (1159308976862417471199966606137 : Int) * 1099511627776 < ((301218634850 : Int)+1) * 4231722585411822117600624640000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G029082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G029082Y * q11EdgeS005G029082P04AtanValue.lo))) = N3.frac (301218634850) 1099511627776 := root129_rdn_cert (301218634850 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (264482661588238882350039040000 : Nat) := by decide +kernel
  have hInt83 : ((301218634854 : Int)-1) * 264482661588238882350039040000 < (72456811054437492995458403069 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (72456811054437492995458403069 : Int) * 1099511627776 ≤ (301218634854 : Int) * 264482661588238882350039040000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G029082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G029082Y * q11EdgeS005G029082P04AtanValue.hi))) = N3.frac (301218634854) 1099511627776 := root129_rup_cert (301218634854 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G029082P04.g.lo = N3.frac (150609317425) (549755813888) := by simp only [q11EdgeS005G029082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (301218634850 : Int) * 549755813888 = (150609317425 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G029082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G029082Y * q11EdgeS005G029082P04AtanValue.lo))) = q11EdgeS005G029082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G029082P04.g.hi = N3.frac (150609317427) (549755813888) := by simp only [q11EdgeS005G029082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (301218634854 : Int) * 549755813888 = (150609317427 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G029082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G029082Y * q11EdgeS005G029082P04AtanValue.hi))) = q11EdgeS005G029082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G029082P04.l.lo = N3.frac (-10567587249) (137438953472) := by simp only [q11EdgeS005G029082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-10567587249 : Int) * 137438953472 = (-10567587249 : Int) * 137438953472 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P04LogValue.lo) = q11EdgeS005G029082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G029082P04.l.hi = N3.frac (-169081395981) (2199023255552) := by simp only [q11EdgeS005G029082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-169081395981 : Int) * 2199023255552 = (-169081395981 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P04LogValue.hi) = q11EdgeS005G029082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G029082P04.a.lo = N3.frac (-1006491990923) (1099511627776) := by simp only [q11EdgeS005G029082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-1006491990923 : Int) * 1099511627776 = (-1006491990923 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G029082P04AtanValue.lo = q11EdgeS005G029082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G029082P04.a.hi = N3.frac (-1006491990921) (1099511627776) := by simp only [q11EdgeS005G029082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-1006491990921 : Int) * 1099511627776 = (-1006491990921 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G029082P04AtanValue.hi = q11EdgeS005G029082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G029082P04_exact : edge (q11EdgeS005G029082X - pinnedEdge 4) q11EdgeS005G029082Y = q11EdgeS005G029082P04 := by
  rw [q11EdgeS005G029082P04U_exact]
  exact q11EdgeS005G029082P04AtU_exact

end Li2Lean.P0.Q11Data
end
