/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G026.Coordinates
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

def q11EdgeS005G026082P05U : Rat := ((-4456830270945813652643 : Rat) / 5905877166353700402500)
def q11EdgeS005G026082P05LogArgument : Rat := ((37171741031566084910120645522745893460885449 : Rat) / 34879385104058013817584622604728662006250000)
def q11EdgeS005G026082P05AtanArgument : Rat := ((-4456830270945813652643 : Rat) / 4160337121862500000000)
theorem q11EdgeS005G026082P05U_exact : q11EdgeS005G026082X - pinnedEdge 5 = q11EdgeS005G026082P05U := by
  have hBridge1 : q11EdgeS005G026082X = N3.frac (1421624499227348399089) (11811754332707400805000) := by simp only [q11EdgeS005G026082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (5905877166353700402500 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1421624499227348399089 : Int) * 32 - (28 : Int) * 11811754332707400805000) * (5905877166353700402500 : Int) = (-4456830270945813652643 : Int) * 11811754332707400805000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G026082X - pinnedEdge 5) = N3.frac (-4456830270945813652643) (5905877166353700402500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G026082P05U = N3.frac (-4456830270945813652643) (5905877166353700402500) := by simp only [q11EdgeS005G026082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (5905877166353700402500 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (5905877166353700402500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-4456830270945813652643 : Int) * 5905877166353700402500 = (-4456830270945813652643 : Int) * 5905877166353700402500 := by decide +kernel
  have hBridge12 : (q11EdgeS005G026082X - pinnedEdge 5) = q11EdgeS005G026082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G026082P05LogArgument_exact : q11EdgeS005G026082P05U ^ 2 + q11EdgeS005G026082Y ^ 2 = q11EdgeS005G026082P05LogArgument := by
  have hBridge1 : q11EdgeS005G026082P05U = N3.frac (-4456830270945813652643) (5905877166353700402500) := by simp only [q11EdgeS005G026082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (5905877166353700402500 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (5905877166353700402500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (34879385104058013817584622604728662006250000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-4456830270945813652643 : Int) * (-4456830270945813652643 : Int) * (34879385104058013817584622604728662006250000 : Int) = (19863336064018934734651739272745893460885449 : Int) * 5905877166353700402500 * 5905877166353700402500 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082P05U * q11EdgeS005G026082P05U) = N3.frac (19863336064018934734651739272745893460885449) (34879385104058013817584622604728662006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P05U ^ 2) = (q11EdgeS005G026082P05U * q11EdgeS005G026082P05U) := pow_two q11EdgeS005G026082P05U
  have hBridge8 : (q11EdgeS005G026082P05U ^ 2) = N3.frac (19863336064018934734651739272745893460885449) (34879385104058013817584622604728662006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082Y = N3.frac (1664134848745000000) (2362350866541480161) := by simp only [q11EdgeS005G026082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5580701616649282210813539616756585921 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1664134848745000000 : Int) * (1664134848745000000 : Int) * (5580701616649282210813539616756585921 : Int) = (2769344794807544028075025000000000000 : Int) * 2362350866541480161 * 2362350866541480161 := by decide +kernel
  have hBridge14 : (q11EdgeS005G026082Y * q11EdgeS005G026082Y) = N3.frac (2769344794807544028075025000000000000) (5580701616649282210813539616756585921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G026082Y ^ 2) = (q11EdgeS005G026082Y * q11EdgeS005G026082Y) := pow_two q11EdgeS005G026082Y
  have hBridge16 : (q11EdgeS005G026082Y ^ 2) = N3.frac (2769344794807544028075025000000000000) (5580701616649282210813539616756585921) := hBridge15.trans hBridge14
  have hInt17 : (34879385104058013817584622604728662006250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5580701616649282210813539616756585921 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (34879385104058013817584622604728662006250000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((19863336064018934734651739272745893460885449 : Int) * 5580701616649282210813539616756585921 + (2769344794807544028075025000000000000 : Int) * 34879385104058013817584622604728662006250000) * (34879385104058013817584622604728662006250000 : Int) = (37171741031566084910120645522745893460885449 : Int) * 34879385104058013817584622604728662006250000 * 5580701616649282210813539616756585921 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G026082P05U ^ 2) + (q11EdgeS005G026082Y ^ 2)) = N3.frac (37171741031566084910120645522745893460885449) (34879385104058013817584622604728662006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G026082P05LogArgument = N3.frac (37171741031566084910120645522745893460885449) (34879385104058013817584622604728662006250000) := by simp only [q11EdgeS005G026082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (34879385104058013817584622604728662006250000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (34879385104058013817584622604728662006250000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (37171741031566084910120645522745893460885449 : Int) * 34879385104058013817584622604728662006250000 = (37171741031566084910120645522745893460885449 : Int) * 34879385104058013817584622604728662006250000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G026082P05U ^ 2) + (q11EdgeS005G026082Y ^ 2)) = q11EdgeS005G026082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G026082P05AtanArgument_exact : q11EdgeS005G026082P05U / q11EdgeS005G026082Y = q11EdgeS005G026082P05AtanArgument := by
  have hBridge1 : q11EdgeS005G026082P05U = N3.frac (-4456830270945813652643) (5905877166353700402500) := by simp only [q11EdgeS005G026082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082Y = N3.frac (1664134848745000000) (2362350866541480161) := by simp only [q11EdgeS005G026082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5905877166353700402500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4160337121862500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1664134848745000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-4456830270945813652643 : Int) * 2362350866541480161 * (4160337121862500000000 : Int) = (-4456830270945813652643 : Int) * 5905877166353700402500 * (1664134848745000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082P05U / q11EdgeS005G026082Y) = N3.frac (-4456830270945813652643) (4160337121862500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G026082P05AtanArgument = N3.frac (-4456830270945813652643) (4160337121862500000000) := by simp only [q11EdgeS005G026082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (4160337121862500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4160337121862500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-4456830270945813652643 : Int) * 4160337121862500000000 = (-4456830270945813652643 : Int) * 4160337121862500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G026082P05U / q11EdgeS005G026082Y) = q11EdgeS005G026082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G026082P05LogK : Int := 0
def q11EdgeS005G026082P05LogDown : Rat := ((1171774140139 : Rat) / 1099511627776)
def q11EdgeS005G026082P05LogUp : Rat := ((292943535035 : Rat) / 274877906944)
def q11EdgeS005G026082P05LogY : Rat := ((72262512363 : Rat) / 2271285767915)
theorem q11EdgeS005G026082P05LogK_exact : logRed q11EdgeS005G026082P05LogArgument = q11EdgeS005G026082P05LogK := by
  have hBridge1 : q11EdgeS005G026082P05LogArgument = N3.frac (37171741031566084910120645522745893460885449) (34879385104058013817584622604728662006250000) := by simp only [q11EdgeS005G026082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (34879385104058013817584622604728662006250000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-15256846748374151630406930455208628029962951 : Int) * 37171741031566084910120645522745893460885449 + (16259562907915871615290651292033701158192500 : Int) * 34879385104058013817584622604728662006250000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G026082P05LogArgument.num = (37171741031566084910120645522745893460885449 : Int) ∧ q11EdgeS005G026082P05LogArgument.den = (34879385104058013817584622604728662006250000 : Nat) := N3.canonical hInt2 (-15256846748374151630406930455208628029962951) (16259562907915871615290651292033701158192500) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 37171741031566084910120645522745893460885449 := by decide +kernel
  have hInt6 : (37171741031566084910120645522745893460885449 : Nat) < 2 ^ (144 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 37171741031566084910120645522745893460885449 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 34879385104058013817584622604728662006250000 := by decide +kernel
  have hInt9 : (34879385104058013817584622604728662006250000 : Nat) < 2 ^ (144 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 34879385104058013817584622604728662006250000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (34879385104058013817584622604728662006250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (34879385104058013817584622604728662006250000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (37171741031566084910120645522745893460885449 : Int) * 1 * (34879385104058013817584622604728662006250000 : Int) = (37171741031566084910120645522745893460885449 : Int) * 34879385104058013817584622604728662006250000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G026082P05LogArgument / pow2z (0 : Int)) = N3.frac (37171741031566084910120645522745893460885449) (34879385104058013817584622604728662006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (34879385104058013817584622604728662006250000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (37171741031566084910120645522745893460885449 : Int) * 3 ≤ (4 : Int) * 34879385104058013817584622604728662006250000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G026082P05LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (34879385104058013817584622604728662006250000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 34879385104058013817584622604728662006250000 ≤ (37171741031566084910120645522745893460885449 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G026082P05LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 144 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G026082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G026082P05LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 37171741031566084910120645522745893460885449 : Int) - (Nat.log2 34879385104058013817584622604728662006250000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G026082P05LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G026082P05LogDown_exact : rdn (q11EdgeS005G026082P05LogArgument / pow2z q11EdgeS005G026082P05LogK) = q11EdgeS005G026082P05LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G026082P05LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G026082P05LogK]
  have hBridge8 : pow2z q11EdgeS005G026082P05LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082P05LogArgument = N3.frac (37171741031566084910120645522745893460885449) (34879385104058013817584622604728662006250000) := by simp only [q11EdgeS005G026082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (34879385104058013817584622604728662006250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (34879385104058013817584622604728662006250000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (37171741031566084910120645522745893460885449 : Int) * 1 * (34879385104058013817584622604728662006250000 : Int) = (37171741031566084910120645522745893460885449 : Int) * 34879385104058013817584622604728662006250000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082P05LogArgument / pow2z q11EdgeS005G026082P05LogK) = N3.frac (37171741031566084910120645522745893460885449) (34879385104058013817584622604728662006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (34879385104058013817584622604728662006250000 : Nat) := by decide +kernel
  have hInt17 : (1171774140139 : Int) * 34879385104058013817584622604728662006250000 ≤ (37171741031566084910120645522745893460885449 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (37171741031566084910120645522745893460885449 : Int) * 1099511627776 < ((1171774140139 : Int)+1) * 34879385104058013817584622604728662006250000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G026082P05LogArgument / pow2z q11EdgeS005G026082P05LogK)) = N3.frac (1171774140139) 1099511627776 := root129_rdn_cert (1171774140139 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G026082P05LogDown = N3.frac (1171774140139) (1099511627776) := by simp only [q11EdgeS005G026082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1171774140139 : Int) * 1099511627776 = (1171774140139 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G026082P05LogArgument / pow2z q11EdgeS005G026082P05LogK)) = q11EdgeS005G026082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G026082P05LogUp_exact : rup (q11EdgeS005G026082P05LogArgument / pow2z q11EdgeS005G026082P05LogK) = q11EdgeS005G026082P05LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G026082P05LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G026082P05LogK]
  have hBridge8 : pow2z q11EdgeS005G026082P05LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082P05LogArgument = N3.frac (37171741031566084910120645522745893460885449) (34879385104058013817584622604728662006250000) := by simp only [q11EdgeS005G026082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (34879385104058013817584622604728662006250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (34879385104058013817584622604728662006250000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (37171741031566084910120645522745893460885449 : Int) * 1 * (34879385104058013817584622604728662006250000 : Int) = (37171741031566084910120645522745893460885449 : Int) * 34879385104058013817584622604728662006250000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082P05LogArgument / pow2z q11EdgeS005G026082P05LogK) = N3.frac (37171741031566084910120645522745893460885449) (34879385104058013817584622604728662006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (34879385104058013817584622604728662006250000 : Nat) := by decide +kernel
  have hInt17 : ((1171774140140 : Int)-1) * 34879385104058013817584622604728662006250000 < (37171741031566084910120645522745893460885449 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (37171741031566084910120645522745893460885449 : Int) * 1099511627776 ≤ (1171774140140 : Int) * 34879385104058013817584622604728662006250000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G026082P05LogArgument / pow2z q11EdgeS005G026082P05LogK)) = N3.frac (1171774140140) 1099511627776 := root129_rup_cert (1171774140140 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G026082P05LogUp = N3.frac (292943535035) (274877906944) := by simp only [q11EdgeS005G026082P05LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1171774140140 : Int) * 274877906944 = (292943535035 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G026082P05LogArgument / pow2z q11EdgeS005G026082P05LogK)) = q11EdgeS005G026082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G026082P05LogY_exact : logCoordinate q11EdgeS005G026082P05LogDown = q11EdgeS005G026082P05LogY := by
  have hBridge1 : q11EdgeS005G026082P05LogDown = N3.frac (1171774140139) (1099511627776) := by simp only [q11EdgeS005G026082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1171774140139 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (72262512363 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G026082P05LogDown - (1 : Rat)) = N3.frac (72262512363) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1171774140139 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2271285767915 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G026082P05LogDown + (1 : Rat)) = N3.frac (2271285767915) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2271285767915 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2271285767915 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (72262512363 : Int) * 1099511627776 * (2271285767915 : Int) = (72262512363 : Int) * 1099511627776 * (2271285767915 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G026082P05LogDown - (1 : Rat)) / (q11EdgeS005G026082P05LogDown + (1 : Rat))) = N3.frac (72262512363) (2271285767915) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G026082P05LogDown = ((q11EdgeS005G026082P05LogDown - (1 : Rat)) / (q11EdgeS005G026082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G026082P05LogDown = N3.frac (72262512363) (2271285767915) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G026082P05LogY = N3.frac (72262512363) (2271285767915) := by simp only [q11EdgeS005G026082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2271285767915 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2271285767915 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (72262512363 : Int) * 2271285767915 = (72262512363 : Int) * 2271285767915 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G026082P05LogDown = q11EdgeS005G026082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G026082P05LogH0 : Rat := ((281420105655884009047639360876054033603056092393142226548637144042411864442355843631202790723060846865718785867620810310807868 : Rat) / 281325125320945726848300856469236890009270114426040157511205304002107304454869153812028405431601690722444307687983892314453125)
def q11EdgeS005G026082P05LogH1 : Rat := ((54566844252983895123596444428890143884656145223467960378089363217713548785937680502578829359737531341 : Rat) / 163601098930408594977759704107545635002666975373810327823779826439299362995567426138520540997840234375)
def q11EdgeS005G026082P05LogH2 : Rat := ((2115755793462647334306692859766913764808552311831000767969477628229407902688 : Rat) / 10571129732587482219277205903617562668978123300856081402008567408580162703125)
def q11EdgeS005G026082P05LogH3 : Rat := ((292969135983766418756041523509076191728585837918727 : Rat) / 2049169312806326879326293569774480427556604735448125)
def q11EdgeS005G026082P05LogH4 : Rat := ((56793126271102658228513396 : Rat) / 510715164913789893101275275)
def q11EdgeS005G026082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G026082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G026082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G026082P05LogP1 : Rat := ((5221870693012727843769 : Rat) / 5158739039533231243447225)
def q11EdgeS005G026082P05LogP2 : Rat := ((27267933534545226557725009521841008072125361 : Rat) / 26612588478004245186055760646421823734501360200625)
def q11EdgeS005G026082P05LogP3 : Rat := ((142389622983060683642760667583338937038665882571944652478590725609 : Rat) / 137287399124512756094509167579448865830884718192936122104007368942599515625)
def q11EdgeS005G026082P05LogP4 : Rat := ((743540199244376132230331619781404121992840460799419911661588931438504178409843699380321 : Rat) / 708229865499604307263029022110587164513709850103075012224155092810819753227564615318270740250390625)
def q11EdgeS005G026082P05LogP5 : Rat := ((3882670775511052133454214962270633397403448779669283678427897160373367786114055090118654684289874727801069849 : Rat) / 3653573056116178270757153980119959610510001486052469578067601350676718239673625374182187083527294684707068931012777822265625)
def q11EdgeS005G026082P05LogP6 : Rat := ((20274804733258163260316856711490540658802414331060471459015296841518782090607707593368113889282553810239860522783068774949128420881 : Rat) / 18847829958373265868576550027526051140942310907028081707887134199757603764708798208612965693523353747031985561263752581893826784956096856484619140625)
theorem q11EdgeS005G026082P05LogH6_exact : hsum (q11EdgeS005G026082P05LogY ^ 2) 6 0 = q11EdgeS005G026082P05LogH6 := by
  have hBridge1 : q11EdgeS005G026082P05LogY = N3.frac (72262512363) (2271285767915) := by simp only [q11EdgeS005G026082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2271285767915 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2271285767915 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5158739039533231243447225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (72262512363 : Int) * (72262512363 : Int) * (5158739039533231243447225 : Int) = (5221870693012727843769 : Int) * 2271285767915 * 2271285767915 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082P05LogY * q11EdgeS005G026082P05LogY) = N3.frac (5221870693012727843769) (5158739039533231243447225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P05LogY ^ 2) = (q11EdgeS005G026082P05LogY * q11EdgeS005G026082P05LogY) := pow_two q11EdgeS005G026082P05LogY
  have hBridge8 : (q11EdgeS005G026082P05LogY ^ 2) = N3.frac (5221870693012727843769) (5158739039533231243447225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082P05LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G026082P05LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G026082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G026082P05LogH5_exact : hsum (q11EdgeS005G026082P05LogY ^ 2) 5 1 = q11EdgeS005G026082P05LogH5 := by
  have hBridge1 : q11EdgeS005G026082P05LogY = N3.frac (72262512363) (2271285767915) := by simp only [q11EdgeS005G026082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2271285767915 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2271285767915 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5158739039533231243447225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (72262512363 : Int) * (72262512363 : Int) * (5158739039533231243447225 : Int) = (5221870693012727843769 : Int) * 2271285767915 * 2271285767915 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082P05LogY * q11EdgeS005G026082P05LogY) = N3.frac (5221870693012727843769) (5158739039533231243447225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P05LogY ^ 2) = (q11EdgeS005G026082P05LogY * q11EdgeS005G026082P05LogY) := pow_two q11EdgeS005G026082P05LogY
  have hBridge8 : (q11EdgeS005G026082P05LogY ^ 2) = N3.frac (5221870693012727843769) (5158739039533231243447225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082P05LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G026082P05LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G026082P05LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G026082P05LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5158739039533231243447225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5221870693012727843769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5158739039533231243447225 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G026082P05LogY ^ 2) * q11EdgeS005G026082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G026082P05LogY ^ 2) * q11EdgeS005G026082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G026082P05LogY ^ 2) * q11EdgeS005G026082P05LogH6)) = q11EdgeS005G026082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G026082P05LogY ^ 2) 5 0 q11EdgeS005G026082P05LogH6 q11EdgeS005G026082P05LogH5 q11EdgeS005G026082P05LogH6_exact hBridge32
theorem q11EdgeS005G026082P05LogH4_exact : hsum (q11EdgeS005G026082P05LogY ^ 2) 4 2 = q11EdgeS005G026082P05LogH4 := by
  have hBridge1 : q11EdgeS005G026082P05LogY = N3.frac (72262512363) (2271285767915) := by simp only [q11EdgeS005G026082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2271285767915 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2271285767915 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5158739039533231243447225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (72262512363 : Int) * (72262512363 : Int) * (5158739039533231243447225 : Int) = (5221870693012727843769 : Int) * 2271285767915 * 2271285767915 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082P05LogY * q11EdgeS005G026082P05LogY) = N3.frac (5221870693012727843769) (5158739039533231243447225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P05LogY ^ 2) = (q11EdgeS005G026082P05LogY * q11EdgeS005G026082P05LogY) := pow_two q11EdgeS005G026082P05LogY
  have hBridge8 : (q11EdgeS005G026082P05LogY ^ 2) = N3.frac (5221870693012727843769) (5158739039533231243447225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082P05LogH4 = N3.frac (56793126271102658228513396) (510715164913789893101275275) := by simp only [q11EdgeS005G026082P05LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G026082P05LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G026082P05LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5158739039533231243447225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (56746129434865543677919475 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5221870693012727843769 : Int) * (1 : Int) * (56746129434865543677919475 : Int) = (5221870693012727843769 : Int) * 5158739039533231243447225 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G026082P05LogY ^ 2) * q11EdgeS005G026082P05LogH5) = N3.frac (5221870693012727843769) (56746129434865543677919475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (56746129434865543677919475 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (510715164913789893101275275 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 56746129434865543677919475 + (5221870693012727843769 : Int) * 9) * (510715164913789893101275275 : Int) = (56793126271102658228513396 : Int) * 9 * 56746129434865543677919475 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G026082P05LogY ^ 2) * q11EdgeS005G026082P05LogH5)) = N3.frac (56793126271102658228513396) (510715164913789893101275275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (510715164913789893101275275 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (510715164913789893101275275 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (56793126271102658228513396 : Int) * 510715164913789893101275275 = (56793126271102658228513396 : Int) * 510715164913789893101275275 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G026082P05LogY ^ 2) * q11EdgeS005G026082P05LogH5)) = q11EdgeS005G026082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G026082P05LogY ^ 2) 4 1 q11EdgeS005G026082P05LogH5 q11EdgeS005G026082P05LogH4 q11EdgeS005G026082P05LogH5_exact hBridge32
theorem q11EdgeS005G026082P05LogH3_exact : hsum (q11EdgeS005G026082P05LogY ^ 2) 3 3 = q11EdgeS005G026082P05LogH3 := by
  have hBridge1 : q11EdgeS005G026082P05LogY = N3.frac (72262512363) (2271285767915) := by simp only [q11EdgeS005G026082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2271285767915 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2271285767915 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5158739039533231243447225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (72262512363 : Int) * (72262512363 : Int) * (5158739039533231243447225 : Int) = (5221870693012727843769 : Int) * 2271285767915 * 2271285767915 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082P05LogY * q11EdgeS005G026082P05LogY) = N3.frac (5221870693012727843769) (5158739039533231243447225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P05LogY ^ 2) = (q11EdgeS005G026082P05LogY * q11EdgeS005G026082P05LogY) := pow_two q11EdgeS005G026082P05LogY
  have hBridge8 : (q11EdgeS005G026082P05LogY ^ 2) = N3.frac (5221870693012727843769) (5158739039533231243447225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082P05LogH3 = N3.frac (292969135983766418756041523509076191728585837918727) (2049169312806326879326293569774480427556604735448125) := by simp only [q11EdgeS005G026082P05LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G026082P05LogH4 = N3.frac (56793126271102658228513396) (510715164913789893101275275) := by simp only [q11EdgeS005G026082P05LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5158739039533231243447225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (510715164913789893101275275 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (292738473258046697046613367110640061079514962206875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5221870693012727843769 : Int) * (56793126271102658228513396 : Int) * (292738473258046697046613367110640061079514962206875 : Int) = (32951817959960244204022342633732949867267958836 : Int) * 5158739039533231243447225 * 510715164913789893101275275 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G026082P05LogY ^ 2) * q11EdgeS005G026082P05LogH4) = N3.frac (32951817959960244204022342633732949867267958836) (292738473258046697046613367110640061079514962206875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (292738473258046697046613367110640061079514962206875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2049169312806326879326293569774480427556604735448125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 292738473258046697046613367110640061079514962206875 + (32951817959960244204022342633732949867267958836 : Int) * 7) * (2049169312806326879326293569774480427556604735448125 : Int) = (292969135983766418756041523509076191728585837918727 : Int) * 7 * 292738473258046697046613367110640061079514962206875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G026082P05LogY ^ 2) * q11EdgeS005G026082P05LogH4)) = N3.frac (292969135983766418756041523509076191728585837918727) (2049169312806326879326293569774480427556604735448125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2049169312806326879326293569774480427556604735448125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2049169312806326879326293569774480427556604735448125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (292969135983766418756041523509076191728585837918727 : Int) * 2049169312806326879326293569774480427556604735448125 = (292969135983766418756041523509076191728585837918727 : Int) * 2049169312806326879326293569774480427556604735448125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G026082P05LogY ^ 2) * q11EdgeS005G026082P05LogH4)) = q11EdgeS005G026082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G026082P05LogY ^ 2) 3 2 q11EdgeS005G026082P05LogH4 q11EdgeS005G026082P05LogH3 q11EdgeS005G026082P05LogH4_exact hBridge32
theorem q11EdgeS005G026082P05LogH2_exact : hsum (q11EdgeS005G026082P05LogY ^ 2) 2 4 = q11EdgeS005G026082P05LogH2 := by
  have hBridge1 : q11EdgeS005G026082P05LogY = N3.frac (72262512363) (2271285767915) := by simp only [q11EdgeS005G026082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2271285767915 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2271285767915 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5158739039533231243447225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (72262512363 : Int) * (72262512363 : Int) * (5158739039533231243447225 : Int) = (5221870693012727843769 : Int) * 2271285767915 * 2271285767915 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082P05LogY * q11EdgeS005G026082P05LogY) = N3.frac (5221870693012727843769) (5158739039533231243447225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P05LogY ^ 2) = (q11EdgeS005G026082P05LogY * q11EdgeS005G026082P05LogY) := pow_two q11EdgeS005G026082P05LogY
  have hBridge8 : (q11EdgeS005G026082P05LogY ^ 2) = N3.frac (5221870693012727843769) (5158739039533231243447225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082P05LogH2 = N3.frac (2115755793462647334306692859766913764808552311831000767969477628229407902688) (10571129732587482219277205903617562668978123300856081402008567408580162703125) := by simp only [q11EdgeS005G026082P05LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G026082P05LogH3 = N3.frac (292969135983766418756041523509076191728585837918727) (2049169312806326879326293569774480427556604735448125) := by simp only [q11EdgeS005G026082P05LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5158739039533231243447225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2049169312806326879326293569774480427556604735448125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (10571129732587482219277205903617562668978123300856081402008567408580162703125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5221870693012727843769 : Int) * (292969135983766418756041523509076191728585837918727 : Int) * (10571129732587482219277205903617562668978123300856081402008567408580162703125 : Int) = (1529846945150890451251679043401231012927651659784487567764146513375362063 : Int) * 5158739039533231243447225 * 2049169312806326879326293569774480427556604735448125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G026082P05LogY ^ 2) * q11EdgeS005G026082P05LogH3) = N3.frac (1529846945150890451251679043401231012927651659784487567764146513375362063) (10571129732587482219277205903617562668978123300856081402008567408580162703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (10571129732587482219277205903617562668978123300856081402008567408580162703125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (10571129732587482219277205903617562668978123300856081402008567408580162703125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 10571129732587482219277205903617562668978123300856081402008567408580162703125 + (1529846945150890451251679043401231012927651659784487567764146513375362063 : Int) * 5) * (10571129732587482219277205903617562668978123300856081402008567408580162703125 : Int) = (2115755793462647334306692859766913764808552311831000767969477628229407902688 : Int) * 5 * 10571129732587482219277205903617562668978123300856081402008567408580162703125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G026082P05LogY ^ 2) * q11EdgeS005G026082P05LogH3)) = N3.frac (2115755793462647334306692859766913764808552311831000767969477628229407902688) (10571129732587482219277205903617562668978123300856081402008567408580162703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10571129732587482219277205903617562668978123300856081402008567408580162703125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (10571129732587482219277205903617562668978123300856081402008567408580162703125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2115755793462647334306692859766913764808552311831000767969477628229407902688 : Int) * 10571129732587482219277205903617562668978123300856081402008567408580162703125 = (2115755793462647334306692859766913764808552311831000767969477628229407902688 : Int) * 10571129732587482219277205903617562668978123300856081402008567408580162703125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G026082P05LogY ^ 2) * q11EdgeS005G026082P05LogH3)) = q11EdgeS005G026082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G026082P05LogY ^ 2) 2 3 q11EdgeS005G026082P05LogH3 q11EdgeS005G026082P05LogH2 q11EdgeS005G026082P05LogH3_exact hBridge32
theorem q11EdgeS005G026082P05LogH1_exact : hsum (q11EdgeS005G026082P05LogY ^ 2) 1 5 = q11EdgeS005G026082P05LogH1 := by
  have hBridge1 : q11EdgeS005G026082P05LogY = N3.frac (72262512363) (2271285767915) := by simp only [q11EdgeS005G026082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2271285767915 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2271285767915 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5158739039533231243447225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (72262512363 : Int) * (72262512363 : Int) * (5158739039533231243447225 : Int) = (5221870693012727843769 : Int) * 2271285767915 * 2271285767915 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082P05LogY * q11EdgeS005G026082P05LogY) = N3.frac (5221870693012727843769) (5158739039533231243447225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P05LogY ^ 2) = (q11EdgeS005G026082P05LogY * q11EdgeS005G026082P05LogY) := pow_two q11EdgeS005G026082P05LogY
  have hBridge8 : (q11EdgeS005G026082P05LogY ^ 2) = N3.frac (5221870693012727843769) (5158739039533231243447225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082P05LogH1 = N3.frac (54566844252983895123596444428890143884656145223467960378089363217713548785937680502578829359737531341) (163601098930408594977759704107545635002666975373810327823779826439299362995567426138520540997840234375) := by simp only [q11EdgeS005G026082P05LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G026082P05LogH2 = N3.frac (2115755793462647334306692859766913764808552311831000767969477628229407902688) (10571129732587482219277205903617562668978123300856081402008567408580162703125) := by simp only [q11EdgeS005G026082P05LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5158739039533231243447225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (10571129732587482219277205903617562668978123300856081402008567408580162703125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (54533699643469531659253234702515211667555658457936775941259942146433120998522475379506846999280078125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5221870693012727843769 : Int) * (2115755793462647334306692859766913764808552311831000767969477628229407902688 : Int) * (54533699643469531659253234702515211667555658457936775941259942146433120998522475379506846999280078125 : Int) = (11048203171454488114403242124977405700162255177061478943140357093475929138401707690660786819151072 : Int) * 5158739039533231243447225 * 10571129732587482219277205903617562668978123300856081402008567408580162703125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G026082P05LogY ^ 2) * q11EdgeS005G026082P05LogH2) = N3.frac (11048203171454488114403242124977405700162255177061478943140357093475929138401707690660786819151072) (54533699643469531659253234702515211667555658457936775941259942146433120998522475379506846999280078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (54533699643469531659253234702515211667555658457936775941259942146433120998522475379506846999280078125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (163601098930408594977759704107545635002666975373810327823779826439299362995567426138520540997840234375 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 54533699643469531659253234702515211667555658457936775941259942146433120998522475379506846999280078125 + (11048203171454488114403242124977405700162255177061478943140357093475929138401707690660786819151072 : Int) * 3) * (163601098930408594977759704107545635002666975373810327823779826439299362995567426138520540997840234375 : Int) = (54566844252983895123596444428890143884656145223467960378089363217713548785937680502578829359737531341 : Int) * 3 * 54533699643469531659253234702515211667555658457936775941259942146433120998522475379506846999280078125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G026082P05LogY ^ 2) * q11EdgeS005G026082P05LogH2)) = N3.frac (54566844252983895123596444428890143884656145223467960378089363217713548785937680502578829359737531341) (163601098930408594977759704107545635002666975373810327823779826439299362995567426138520540997840234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (163601098930408594977759704107545635002666975373810327823779826439299362995567426138520540997840234375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (163601098930408594977759704107545635002666975373810327823779826439299362995567426138520540997840234375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (54566844252983895123596444428890143884656145223467960378089363217713548785937680502578829359737531341 : Int) * 163601098930408594977759704107545635002666975373810327823779826439299362995567426138520540997840234375 = (54566844252983895123596444428890143884656145223467960378089363217713548785937680502578829359737531341 : Int) * 163601098930408594977759704107545635002666975373810327823779826439299362995567426138520540997840234375 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G026082P05LogY ^ 2) * q11EdgeS005G026082P05LogH2)) = q11EdgeS005G026082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G026082P05LogY ^ 2) 1 4 q11EdgeS005G026082P05LogH2 q11EdgeS005G026082P05LogH1 q11EdgeS005G026082P05LogH2_exact hBridge32
theorem q11EdgeS005G026082P05LogH0_exact : hsum (q11EdgeS005G026082P05LogY ^ 2) 0 6 = q11EdgeS005G026082P05LogH0 := by
  have hBridge1 : q11EdgeS005G026082P05LogY = N3.frac (72262512363) (2271285767915) := by simp only [q11EdgeS005G026082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2271285767915 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2271285767915 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5158739039533231243447225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (72262512363 : Int) * (72262512363 : Int) * (5158739039533231243447225 : Int) = (5221870693012727843769 : Int) * 2271285767915 * 2271285767915 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082P05LogY * q11EdgeS005G026082P05LogY) = N3.frac (5221870693012727843769) (5158739039533231243447225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P05LogY ^ 2) = (q11EdgeS005G026082P05LogY * q11EdgeS005G026082P05LogY) := pow_two q11EdgeS005G026082P05LogY
  have hBridge8 : (q11EdgeS005G026082P05LogY ^ 2) = N3.frac (5221870693012727843769) (5158739039533231243447225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082P05LogH0 = N3.frac (281420105655884009047639360876054033603056092393142226548637144042411864442355843631202790723060846865718785867620810310807868) (281325125320945726848300856469236890009270114426040157511205304002107304454869153812028405431601690722444307687983892314453125) := by simp only [q11EdgeS005G026082P05LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G026082P05LogH1 = N3.frac (54566844252983895123596444428890143884656145223467960378089363217713548785937680502578829359737531341) (163601098930408594977759704107545635002666975373810327823779826439299362995567426138520540997840234375) := by simp only [q11EdgeS005G026082P05LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5158739039533231243447225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (163601098930408594977759704107545635002666975373810327823779826439299362995567426138520540997840234375 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (281325125320945726848300856469236890009270114426040157511205304002107304454869153812028405431601690722444307687983892314453125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5221870693012727843769 : Int) * (54566844252983895123596444428890143884656145223467960378089363217713548785937680502578829359737531341 : Int) * (281325125320945726848300856469236890009270114426040157511205304002107304454869153812028405431601690722444307687983892314453125 : Int) = (94980334938282199338504406817143593785977967102069037431840040304559987486689819174385291459156143274478179636917996354743 : Int) * 5158739039533231243447225 * 163601098930408594977759704107545635002666975373810327823779826439299362995567426138520540997840234375 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G026082P05LogY ^ 2) * q11EdgeS005G026082P05LogH1) = N3.frac (94980334938282199338504406817143593785977967102069037431840040304559987486689819174385291459156143274478179636917996354743) (281325125320945726848300856469236890009270114426040157511205304002107304454869153812028405431601690722444307687983892314453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (281325125320945726848300856469236890009270114426040157511205304002107304454869153812028405431601690722444307687983892314453125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (281325125320945726848300856469236890009270114426040157511205304002107304454869153812028405431601690722444307687983892314453125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 281325125320945726848300856469236890009270114426040157511205304002107304454869153812028405431601690722444307687983892314453125 + (94980334938282199338504406817143593785977967102069037431840040304559987486689819174385291459156143274478179636917996354743 : Int) * 1) * (281325125320945726848300856469236890009270114426040157511205304002107304454869153812028405431601690722444307687983892314453125 : Int) = (281420105655884009047639360876054033603056092393142226548637144042411864442355843631202790723060846865718785867620810310807868 : Int) * 1 * 281325125320945726848300856469236890009270114426040157511205304002107304454869153812028405431601690722444307687983892314453125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G026082P05LogY ^ 2) * q11EdgeS005G026082P05LogH1)) = N3.frac (281420105655884009047639360876054033603056092393142226548637144042411864442355843631202790723060846865718785867620810310807868) (281325125320945726848300856469236890009270114426040157511205304002107304454869153812028405431601690722444307687983892314453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (281325125320945726848300856469236890009270114426040157511205304002107304454869153812028405431601690722444307687983892314453125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (281325125320945726848300856469236890009270114426040157511205304002107304454869153812028405431601690722444307687983892314453125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (281420105655884009047639360876054033603056092393142226548637144042411864442355843631202790723060846865718785867620810310807868 : Int) * 281325125320945726848300856469236890009270114426040157511205304002107304454869153812028405431601690722444307687983892314453125 = (281420105655884009047639360876054033603056092393142226548637144042411864442355843631202790723060846865718785867620810310807868 : Int) * 281325125320945726848300856469236890009270114426040157511205304002107304454869153812028405431601690722444307687983892314453125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G026082P05LogY ^ 2) * q11EdgeS005G026082P05LogH1)) = q11EdgeS005G026082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G026082P05LogY ^ 2) 0 5 q11EdgeS005G026082P05LogH1 q11EdgeS005G026082P05LogH0 q11EdgeS005G026082P05LogH1_exact hBridge32
theorem q11EdgeS005G026082P05LogP0_exact : (q11EdgeS005G026082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G026082P05LogP0 := by
  have hBridge1 : q11EdgeS005G026082P05LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G026082P05LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G026082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G026082P05LogP1_exact : (q11EdgeS005G026082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G026082P05LogP1 := by
  have hBridge1 : q11EdgeS005G026082P05LogP1 = N3.frac (5221870693012727843769) (5158739039533231243447225) := by simp only [q11EdgeS005G026082P05LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082P05LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G026082P05LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082P05LogY = N3.frac (72262512363) (2271285767915) := by simp only [q11EdgeS005G026082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2271285767915 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2271285767915 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5158739039533231243447225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (72262512363 : Int) * (72262512363 : Int) * (5158739039533231243447225 : Int) = (5221870693012727843769 : Int) * 2271285767915 * 2271285767915 := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082P05LogY * q11EdgeS005G026082P05LogY) = N3.frac (5221870693012727843769) (5158739039533231243447225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P05LogY ^ 2) = (q11EdgeS005G026082P05LogY * q11EdgeS005G026082P05LogY) := pow_two q11EdgeS005G026082P05LogY
  have hBridge10 : (q11EdgeS005G026082P05LogY ^ 2) = N3.frac (5221870693012727843769) (5158739039533231243447225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5158739039533231243447225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5158739039533231243447225 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (5221870693012727843769 : Int) * (5158739039533231243447225 : Int) = (5221870693012727843769 : Int) * 1 * 5158739039533231243447225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082P05LogP0 * (q11EdgeS005G026082P05LogY ^ 2)) = N3.frac (5221870693012727843769) (5158739039533231243447225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5158739039533231243447225 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5158739039533231243447225 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5221870693012727843769 : Int) * 5158739039533231243447225 = (5221870693012727843769 : Int) * 5158739039533231243447225 := by decide +kernel
  have hBridge19 : (q11EdgeS005G026082P05LogP0 * (q11EdgeS005G026082P05LogY ^ 2)) = q11EdgeS005G026082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P05LogY ^ 2) 0 q11EdgeS005G026082P05LogP0 q11EdgeS005G026082P05LogP1 q11EdgeS005G026082P05LogP0_exact hBridge19
theorem q11EdgeS005G026082P05LogP2_exact : (q11EdgeS005G026082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G026082P05LogP2 := by
  have hBridge1 : q11EdgeS005G026082P05LogP2 = N3.frac (27267933534545226557725009521841008072125361) (26612588478004245186055760646421823734501360200625) := by simp only [q11EdgeS005G026082P05LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082P05LogP1 = N3.frac (5221870693012727843769) (5158739039533231243447225) := by simp only [q11EdgeS005G026082P05LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082P05LogY = N3.frac (72262512363) (2271285767915) := by simp only [q11EdgeS005G026082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2271285767915 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2271285767915 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5158739039533231243447225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (72262512363 : Int) * (72262512363 : Int) * (5158739039533231243447225 : Int) = (5221870693012727843769 : Int) * 2271285767915 * 2271285767915 := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082P05LogY * q11EdgeS005G026082P05LogY) = N3.frac (5221870693012727843769) (5158739039533231243447225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P05LogY ^ 2) = (q11EdgeS005G026082P05LogY * q11EdgeS005G026082P05LogY) := pow_two q11EdgeS005G026082P05LogY
  have hBridge10 : (q11EdgeS005G026082P05LogY ^ 2) = N3.frac (5221870693012727843769) (5158739039533231243447225) := hBridge9.trans hBridge8
  have hInt11 : (5158739039533231243447225 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5158739039533231243447225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (26612588478004245186055760646421823734501360200625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5221870693012727843769 : Int) * (5221870693012727843769 : Int) * (26612588478004245186055760646421823734501360200625 : Int) = (27267933534545226557725009521841008072125361 : Int) * 5158739039533231243447225 * 5158739039533231243447225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082P05LogP1 * (q11EdgeS005G026082P05LogY ^ 2)) = N3.frac (27267933534545226557725009521841008072125361) (26612588478004245186055760646421823734501360200625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (26612588478004245186055760646421823734501360200625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (26612588478004245186055760646421823734501360200625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (27267933534545226557725009521841008072125361 : Int) * 26612588478004245186055760646421823734501360200625 = (27267933534545226557725009521841008072125361 : Int) * 26612588478004245186055760646421823734501360200625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G026082P05LogP1 * (q11EdgeS005G026082P05LogY ^ 2)) = q11EdgeS005G026082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P05LogY ^ 2) 1 q11EdgeS005G026082P05LogP1 q11EdgeS005G026082P05LogP2 q11EdgeS005G026082P05LogP1_exact hBridge19
theorem q11EdgeS005G026082P05LogP3_exact : (q11EdgeS005G026082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G026082P05LogP3 := by
  have hBridge1 : q11EdgeS005G026082P05LogP3 = N3.frac (142389622983060683642760667583338937038665882571944652478590725609) (137287399124512756094509167579448865830884718192936122104007368942599515625) := by simp only [q11EdgeS005G026082P05LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082P05LogP2 = N3.frac (27267933534545226557725009521841008072125361) (26612588478004245186055760646421823734501360200625) := by simp only [q11EdgeS005G026082P05LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082P05LogY = N3.frac (72262512363) (2271285767915) := by simp only [q11EdgeS005G026082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2271285767915 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2271285767915 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5158739039533231243447225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (72262512363 : Int) * (72262512363 : Int) * (5158739039533231243447225 : Int) = (5221870693012727843769 : Int) * 2271285767915 * 2271285767915 := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082P05LogY * q11EdgeS005G026082P05LogY) = N3.frac (5221870693012727843769) (5158739039533231243447225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P05LogY ^ 2) = (q11EdgeS005G026082P05LogY * q11EdgeS005G026082P05LogY) := pow_two q11EdgeS005G026082P05LogY
  have hBridge10 : (q11EdgeS005G026082P05LogY ^ 2) = N3.frac (5221870693012727843769) (5158739039533231243447225) := hBridge9.trans hBridge8
  have hInt11 : (26612588478004245186055760646421823734501360200625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5158739039533231243447225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (137287399124512756094509167579448865830884718192936122104007368942599515625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (27267933534545226557725009521841008072125361 : Int) * (5221870693012727843769 : Int) * (137287399124512756094509167579448865830884718192936122104007368942599515625 : Int) = (142389622983060683642760667583338937038665882571944652478590725609 : Int) * 26612588478004245186055760646421823734501360200625 * 5158739039533231243447225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082P05LogP2 * (q11EdgeS005G026082P05LogY ^ 2)) = N3.frac (142389622983060683642760667583338937038665882571944652478590725609) (137287399124512756094509167579448865830884718192936122104007368942599515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (137287399124512756094509167579448865830884718192936122104007368942599515625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (137287399124512756094509167579448865830884718192936122104007368942599515625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (142389622983060683642760667583338937038665882571944652478590725609 : Int) * 137287399124512756094509167579448865830884718192936122104007368942599515625 = (142389622983060683642760667583338937038665882571944652478590725609 : Int) * 137287399124512756094509167579448865830884718192936122104007368942599515625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G026082P05LogP2 * (q11EdgeS005G026082P05LogY ^ 2)) = q11EdgeS005G026082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P05LogY ^ 2) 2 q11EdgeS005G026082P05LogP2 q11EdgeS005G026082P05LogP3 q11EdgeS005G026082P05LogP2_exact hBridge19
theorem q11EdgeS005G026082P05LogP4_exact : (q11EdgeS005G026082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G026082P05LogP4 := by
  have hBridge1 : q11EdgeS005G026082P05LogP4 = N3.frac (743540199244376132230331619781404121992840460799419911661588931438504178409843699380321) (708229865499604307263029022110587164513709850103075012224155092810819753227564615318270740250390625) := by simp only [q11EdgeS005G026082P05LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082P05LogP3 = N3.frac (142389622983060683642760667583338937038665882571944652478590725609) (137287399124512756094509167579448865830884718192936122104007368942599515625) := by simp only [q11EdgeS005G026082P05LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082P05LogY = N3.frac (72262512363) (2271285767915) := by simp only [q11EdgeS005G026082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2271285767915 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2271285767915 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5158739039533231243447225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (72262512363 : Int) * (72262512363 : Int) * (5158739039533231243447225 : Int) = (5221870693012727843769 : Int) * 2271285767915 * 2271285767915 := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082P05LogY * q11EdgeS005G026082P05LogY) = N3.frac (5221870693012727843769) (5158739039533231243447225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P05LogY ^ 2) = (q11EdgeS005G026082P05LogY * q11EdgeS005G026082P05LogY) := pow_two q11EdgeS005G026082P05LogY
  have hBridge10 : (q11EdgeS005G026082P05LogY ^ 2) = N3.frac (5221870693012727843769) (5158739039533231243447225) := hBridge9.trans hBridge8
  have hInt11 : (137287399124512756094509167579448865830884718192936122104007368942599515625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5158739039533231243447225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (708229865499604307263029022110587164513709850103075012224155092810819753227564615318270740250390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (142389622983060683642760667583338937038665882571944652478590725609 : Int) * (5221870693012727843769 : Int) * (708229865499604307263029022110587164513709850103075012224155092810819753227564615318270740250390625 : Int) = (743540199244376132230331619781404121992840460799419911661588931438504178409843699380321 : Int) * 137287399124512756094509167579448865830884718192936122104007368942599515625 * 5158739039533231243447225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082P05LogP3 * (q11EdgeS005G026082P05LogY ^ 2)) = N3.frac (743540199244376132230331619781404121992840460799419911661588931438504178409843699380321) (708229865499604307263029022110587164513709850103075012224155092810819753227564615318270740250390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (708229865499604307263029022110587164513709850103075012224155092810819753227564615318270740250390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (708229865499604307263029022110587164513709850103075012224155092810819753227564615318270740250390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (743540199244376132230331619781404121992840460799419911661588931438504178409843699380321 : Int) * 708229865499604307263029022110587164513709850103075012224155092810819753227564615318270740250390625 = (743540199244376132230331619781404121992840460799419911661588931438504178409843699380321 : Int) * 708229865499604307263029022110587164513709850103075012224155092810819753227564615318270740250390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G026082P05LogP3 * (q11EdgeS005G026082P05LogY ^ 2)) = q11EdgeS005G026082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P05LogY ^ 2) 3 q11EdgeS005G026082P05LogP3 q11EdgeS005G026082P05LogP4 q11EdgeS005G026082P05LogP3_exact hBridge19
theorem q11EdgeS005G026082P05LogP5_exact : (q11EdgeS005G026082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G026082P05LogP5 := by
  have hBridge1 : q11EdgeS005G026082P05LogP5 = N3.frac (3882670775511052133454214962270633397403448779669283678427897160373367786114055090118654684289874727801069849) (3653573056116178270757153980119959610510001486052469578067601350676718239673625374182187083527294684707068931012777822265625) := by simp only [q11EdgeS005G026082P05LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082P05LogP4 = N3.frac (743540199244376132230331619781404121992840460799419911661588931438504178409843699380321) (708229865499604307263029022110587164513709850103075012224155092810819753227564615318270740250390625) := by simp only [q11EdgeS005G026082P05LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082P05LogY = N3.frac (72262512363) (2271285767915) := by simp only [q11EdgeS005G026082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2271285767915 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2271285767915 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5158739039533231243447225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (72262512363 : Int) * (72262512363 : Int) * (5158739039533231243447225 : Int) = (5221870693012727843769 : Int) * 2271285767915 * 2271285767915 := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082P05LogY * q11EdgeS005G026082P05LogY) = N3.frac (5221870693012727843769) (5158739039533231243447225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P05LogY ^ 2) = (q11EdgeS005G026082P05LogY * q11EdgeS005G026082P05LogY) := pow_two q11EdgeS005G026082P05LogY
  have hBridge10 : (q11EdgeS005G026082P05LogY ^ 2) = N3.frac (5221870693012727843769) (5158739039533231243447225) := hBridge9.trans hBridge8
  have hInt11 : (708229865499604307263029022110587164513709850103075012224155092810819753227564615318270740250390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5158739039533231243447225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3653573056116178270757153980119959610510001486052469578067601350676718239673625374182187083527294684707068931012777822265625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (743540199244376132230331619781404121992840460799419911661588931438504178409843699380321 : Int) * (5221870693012727843769 : Int) * (3653573056116178270757153980119959610510001486052469578067601350676718239673625374182187083527294684707068931012777822265625 : Int) = (3882670775511052133454214962270633397403448779669283678427897160373367786114055090118654684289874727801069849 : Int) * 708229865499604307263029022110587164513709850103075012224155092810819753227564615318270740250390625 * 5158739039533231243447225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082P05LogP4 * (q11EdgeS005G026082P05LogY ^ 2)) = N3.frac (3882670775511052133454214962270633397403448779669283678427897160373367786114055090118654684289874727801069849) (3653573056116178270757153980119959610510001486052469578067601350676718239673625374182187083527294684707068931012777822265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3653573056116178270757153980119959610510001486052469578067601350676718239673625374182187083527294684707068931012777822265625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3653573056116178270757153980119959610510001486052469578067601350676718239673625374182187083527294684707068931012777822265625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3882670775511052133454214962270633397403448779669283678427897160373367786114055090118654684289874727801069849 : Int) * 3653573056116178270757153980119959610510001486052469578067601350676718239673625374182187083527294684707068931012777822265625 = (3882670775511052133454214962270633397403448779669283678427897160373367786114055090118654684289874727801069849 : Int) * 3653573056116178270757153980119959610510001486052469578067601350676718239673625374182187083527294684707068931012777822265625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G026082P05LogP4 * (q11EdgeS005G026082P05LogY ^ 2)) = q11EdgeS005G026082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P05LogY ^ 2) 4 q11EdgeS005G026082P05LogP4 q11EdgeS005G026082P05LogP5 q11EdgeS005G026082P05LogP4_exact hBridge19
theorem q11EdgeS005G026082P05LogP6_exact : (q11EdgeS005G026082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G026082P05LogP6 := by
  have hBridge1 : q11EdgeS005G026082P05LogP6 = N3.frac (20274804733258163260316856711490540658802414331060471459015296841518782090607707593368113889282553810239860522783068774949128420881) (18847829958373265868576550027526051140942310907028081707887134199757603764708798208612965693523353747031985561263752581893826784956096856484619140625) := by simp only [q11EdgeS005G026082P05LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082P05LogP5 = N3.frac (3882670775511052133454214962270633397403448779669283678427897160373367786114055090118654684289874727801069849) (3653573056116178270757153980119959610510001486052469578067601350676718239673625374182187083527294684707068931012777822265625) := by simp only [q11EdgeS005G026082P05LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082P05LogY = N3.frac (72262512363) (2271285767915) := by simp only [q11EdgeS005G026082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2271285767915 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2271285767915 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5158739039533231243447225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (72262512363 : Int) * (72262512363 : Int) * (5158739039533231243447225 : Int) = (5221870693012727843769 : Int) * 2271285767915 * 2271285767915 := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082P05LogY * q11EdgeS005G026082P05LogY) = N3.frac (5221870693012727843769) (5158739039533231243447225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P05LogY ^ 2) = (q11EdgeS005G026082P05LogY * q11EdgeS005G026082P05LogY) := pow_two q11EdgeS005G026082P05LogY
  have hBridge10 : (q11EdgeS005G026082P05LogY ^ 2) = N3.frac (5221870693012727843769) (5158739039533231243447225) := hBridge9.trans hBridge8
  have hInt11 : (3653573056116178270757153980119959610510001486052469578067601350676718239673625374182187083527294684707068931012777822265625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5158739039533231243447225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (18847829958373265868576550027526051140942310907028081707887134199757603764708798208612965693523353747031985561263752581893826784956096856484619140625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3882670775511052133454214962270633397403448779669283678427897160373367786114055090118654684289874727801069849 : Int) * (5221870693012727843769 : Int) * (18847829958373265868576550027526051140942310907028081707887134199757603764708798208612965693523353747031985561263752581893826784956096856484619140625 : Int) = (20274804733258163260316856711490540658802414331060471459015296841518782090607707593368113889282553810239860522783068774949128420881 : Int) * 3653573056116178270757153980119959610510001486052469578067601350676718239673625374182187083527294684707068931012777822265625 * 5158739039533231243447225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082P05LogP5 * (q11EdgeS005G026082P05LogY ^ 2)) = N3.frac (20274804733258163260316856711490540658802414331060471459015296841518782090607707593368113889282553810239860522783068774949128420881) (18847829958373265868576550027526051140942310907028081707887134199757603764708798208612965693523353747031985561263752581893826784956096856484619140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (18847829958373265868576550027526051140942310907028081707887134199757603764708798208612965693523353747031985561263752581893826784956096856484619140625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (18847829958373265868576550027526051140942310907028081707887134199757603764708798208612965693523353747031985561263752581893826784956096856484619140625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (20274804733258163260316856711490540658802414331060471459015296841518782090607707593368113889282553810239860522783068774949128420881 : Int) * 18847829958373265868576550027526051140942310907028081707887134199757603764708798208612965693523353747031985561263752581893826784956096856484619140625 = (20274804733258163260316856711490540658802414331060471459015296841518782090607707593368113889282553810239860522783068774949128420881 : Int) * 18847829958373265868576550027526051140942310907028081707887134199757603764708798208612965693523353747031985561263752581893826784956096856484619140625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G026082P05LogP5 * (q11EdgeS005G026082P05LogY ^ 2)) = q11EdgeS005G026082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P05LogY ^ 2) 5 q11EdgeS005G026082P05LogP5 q11EdgeS005G026082P05LogP6 q11EdgeS005G026082P05LogP5_exact hBridge19
def q11EdgeS005G026082P05LogPositive : QI := ⟨((8748381491 : Rat) / 137438953472), ((34993525965 : Rat) / 549755813888)⟩
theorem q11EdgeS005G026082P05LogPositive_exact : logPos q11EdgeS005G026082P05LogArgument q11EdgeS005G026082P05LogK = q11EdgeS005G026082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G026082P05LogArgument q11EdgeS005G026082P05LogK q11EdgeS005G026082P05LogDown q11EdgeS005G026082P05LogUp q11EdgeS005G026082P05LogY q11EdgeS005G026082P05LogH0 q11EdgeS005G026082P05LogP6 q11EdgeS005G026082P05LogPositive
    q11EdgeS005G026082P05LogDown_exact q11EdgeS005G026082P05LogUp_exact q11EdgeS005G026082P05LogY_exact q11EdgeS005G026082P05LogH0_exact q11EdgeS005G026082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G026082P05LogDown = N3.frac (1171774140139) (1099511627776) := by simp only [q11EdgeS005G026082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G026082P05LogUp = N3.frac (292943535035) (274877906944) := by simp only [q11EdgeS005G026082P05LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G026082P05LogY = N3.frac (72262512363) (2271285767915) := by simp only [q11EdgeS005G026082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G026082P05LogH0 = N3.frac (281420105655884009047639360876054033603056092393142226548637144042411864442355843631202790723060846865718785867620810310807868) (281325125320945726848300856469236890009270114426040157511205304002107304454869153812028405431601690722444307687983892314453125) := by simp only [q11EdgeS005G026082P05LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G026082P05LogP6 = N3.frac (20274804733258163260316856711490540658802414331060471459015296841518782090607707593368113889282553810239860522783068774949128420881) (18847829958373265868576550027526051140942310907028081707887134199757603764708798208612965693523353747031985561263752581893826784956096856484619140625) := by simp only [q11EdgeS005G026082P05LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1171774140139 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G026082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2271285767915 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2271285767915 ≤ (72262512363 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G026082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2271285767915 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (281325125320945726848300856469236890009270114426040157511205304002107304454869153812028405431601690722444307687983892314453125 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (638969753298367826038680843498682905298751463312808538625465494117647311777008186476799186394508403120939250512923033073583332668896484375 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (72262512363 : Int) * (281420105655884009047639360876054033603056092393142226548637144042411864442355843631202790723060846865718785867620810310807868 : Int) * (638969753298367826038680843498682905298751463312808538625465494117647311777008186476799186394508403120939250512923033073583332668896484375 : Int) = (20336123864155084427499043171271273113896858311141910402388238442165799150603619251245086477185286155835253564640298486480831433867672084 : Int) * 2271285767915 * 281325125320945726848300856469236890009270114426040157511205304002107304454869153812028405431601690722444307687983892314453125 := by decide +kernel
  have hBridge21 : (q11EdgeS005G026082P05LogY * q11EdgeS005G026082P05LogH0) = N3.frac (20336123864155084427499043171271273113896858311141910402388238442165799150603619251245086477185286155835253564640298486480831433867672084) (638969753298367826038680843498682905298751463312808538625465494117647311777008186476799186394508403120939250512923033073583332668896484375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (638969753298367826038680843498682905298751463312808538625465494117647311777008186476799186394508403120939250512923033073583332668896484375 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (638969753298367826038680843498682905298751463312808538625465494117647311777008186476799186394508403120939250512923033073583332668896484375 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (20336123864155084427499043171271273113896858311141910402388238442165799150603619251245086477185286155835253564640298486480831433867672084 : Int) * (638969753298367826038680843498682905298751463312808538625465494117647311777008186476799186394508403120939250512923033073583332668896484375 : Int) = (40672247728310168854998086342542546227793716622283820804776476884331598301207238502490172954370572311670507129280596972961662867735344168 : Int) * 1 * 638969753298367826038680843498682905298751463312808538625465494117647311777008186476799186394508403120939250512923033073583332668896484375 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G026082P05LogY * q11EdgeS005G026082P05LogH0)) = N3.frac (40672247728310168854998086342542546227793716622283820804776476884331598301207238502490172954370572311670507129280596972961662867735344168) (638969753298367826038680843498682905298751463312808538625465494117647311777008186476799186394508403120939250512923033073583332668896484375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2271285767915 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (18847829958373265868576550027526051140942310907028081707887134199757603764708798208612965693523353747031985561263752581893826784956096856484619140625 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (42808807940535165652516348897230921453322718525183956732367794313045108073586917715606276152239741057313735977582134560821284294267004018241785732200760498046875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (72262512363 : Int) * (20274804733258163260316856711490540658802414331060471459015296841518782090607707593368113889282553810239860522783068774949128420881 : Int) * (42808807940535165652516348897230921453322718525183956732367794313045108073586917715606276152239741057313735977582134560821284294267004018241785732200760498046875 : Int) = (1465108327694478939869319245411384718514263630372505693707701535816365842519242456148852306734272557912670677023007150516840657209987929851803 : Int) * 2271285767915 * 18847829958373265868576550027526051140942310907028081707887134199757603764708798208612965693523353747031985561263752581893826784956096856484619140625 := by decide +kernel
  have hBridge31 : (q11EdgeS005G026082P05LogY * q11EdgeS005G026082P05LogP6) = N3.frac (1465108327694478939869319245411384718514263630372505693707701535816365842519242456148852306734272557912670677023007150516840657209987929851803) (42808807940535165652516348897230921453322718525183956732367794313045108073586917715606276152239741057313735977582134560821284294267004018241785732200760498046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2271285767915 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2271285767915 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (5158739039533231243447225 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (72262512363 : Int) * (72262512363 : Int) * (5158739039533231243447225 : Int) = (5221870693012727843769 : Int) * 2271285767915 * 2271285767915 := by decide +kernel
  have hBridge36 : (q11EdgeS005G026082P05LogY * q11EdgeS005G026082P05LogY) = N3.frac (5221870693012727843769) (5158739039533231243447225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G026082P05LogY ^ 2) = (q11EdgeS005G026082P05LogY * q11EdgeS005G026082P05LogY) := pow_two q11EdgeS005G026082P05LogY
  have hBridge38 : (q11EdgeS005G026082P05LogY ^ 2) = N3.frac (5221870693012727843769) (5158739039533231243447225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (5158739039533231243447225 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (5158739039533231243447225 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 5158739039533231243447225 - (5221870693012727843769 : Int) * 1) * (5158739039533231243447225 : Int) = (5153517168840218515603456 : Int) * 1 * 5158739039533231243447225 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G026082P05LogY ^ 2)) = N3.frac (5153517168840218515603456) (5158739039533231243447225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (42808807940535165652516348897230921453322718525183956732367794313045108073586917715606276152239741057313735977582134560821284294267004018241785732200760498046875 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (5158739039533231243447225 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (42765475246658927733779743600098729137125230875169152406000725711363654300622078461013101903020995102963254444851728080419145554593790223268438238822400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5153517168840218515603456 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (1465108327694478939869319245411384718514263630372505693707701535816365842519242456148852306734272557912670677023007150516840657209987929851803 : Int) * 5158739039533231243447225 * (42765475246658927733779743600098729137125230875169152406000725711363654300622078461013101903020995102963254444851728080419145554593790223268438238822400000000000 : Int) = (1465108327694478939869319245411384718514263630372505693707701535816365842519242456148852306734272557912670677023007150516840657209987929851803 : Int) * 42808807940535165652516348897230921453322718525183956732367794313045108073586917715606276152239741057313735977582134560821284294267004018241785732200760498046875 * (5153517168840218515603456 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G026082P05LogY * q11EdgeS005G026082P05LogP6) / ((1 : Rat) - (q11EdgeS005G026082P05LogY ^ 2))) = N3.frac (1465108327694478939869319245411384718514263630372505693707701535816365842519242456148852306734272557912670677023007150516840657209987929851803) (42765475246658927733779743600098729137125230875169152406000725711363654300622078461013101903020995102963254444851728080419145554593790223268438238822400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (42765475246658927733779743600098729137125230875169152406000725711363654300622078461013101903020995102963254444851728080419145554593790223268438238822400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (21382737623329463866889871800049364568562615437584576203000362855681827150311039230506550951510497551481627222425864040209572777296895111634219119411200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (1465108327694478939869319245411384718514263630372505693707701535816365842519242456148852306734272557912670677023007150516840657209987929851803 : Int) * (21382737623329463866889871800049364568562615437584576203000362855681827150311039230506550951510497551481627222425864040209572777296895111634219119411200000000000 : Int) = (1465108327694478939869319245411384718514263630372505693707701535816365842519242456148852306734272557912670677023007150516840657209987929851803 : Int) * 1 * 42765475246658927733779743600098729137125230875169152406000725711363654300622078461013101903020995102963254444851728080419145554593790223268438238822400000000000 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G026082P05LogY * q11EdgeS005G026082P05LogP6) / ((1 : Rat) - (q11EdgeS005G026082P05LogY ^ 2)))) = N3.frac (1465108327694478939869319245411384718514263630372505693707701535816365842519242456148852306734272557912670677023007150516840657209987929851803) (21382737623329463866889871800049364568562615437584576203000362855681827150311039230506550951510497551481627222425864040209572777296895111634219119411200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G026082P05LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G026082P05LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G026082P05LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G026082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((292943535035 : Int) * 1099511627776 - (1171774140139 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G026082P05LogUp - q11EdgeS005G026082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1171774140139 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1171774140139 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1171774140139 : Int) = (1 : Int) * 1099511627776 * (1171774140139 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G026082P05LogUp - q11EdgeS005G026082P05LogDown) / q11EdgeS005G026082P05LogDown) = N3.frac (1) (1171774140139) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (638969753298367826038680843498682905298751463312808538625465494117647311777008186476799186394508403120939250512923033073583332668896484375 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (21382737623329463866889871800049364568562615437584576203000362855681827150311039230506550951510497551481627222425864040209572777296895111634219119411200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (1646470796996368717750520128603801071779321388694012367631027939887500690573950020749004423266308311464085296126791531096137103851860923595834872194662400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((40672247728310168854998086342542546227793716622283820804776476884331598301207238502490172954370572311670507129280596972961662867735344168 : Int) * 21382737623329463866889871800049364568562615437584576203000362855681827150311039230506550951510497551481627222425864040209572777296895111634219119411200000000000 - (1465108327694478939869319245411384718514263630372505693707701535816365842519242456148852306734272557912670677023007150516840657209987929851803 : Int) * 638969753298367826038680843498682905298751463312808538625465494117647311777008186476799186394508403120939250512923033073583332668896484375) * (1646470796996368717750520128603801071779321388694012367631027939887500690573950020749004423266308311464085296126791531096137103851860923595834872194662400000000000 : Int) = (104802563481584515105060831784185233853313999144937219159000081915862233450708609079830727474970559517414632425350268412633985445150801862079000265512414586533473 : Int) * 638969753298367826038680843498682905298751463312808538625465494117647311777008186476799186394508403120939250512923033073583332668896484375 * 21382737623329463866889871800049364568562615437584576203000362855681827150311039230506550951510497551481627222425864040209572777296895111634219119411200000000000 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G026082P05LogY * q11EdgeS005G026082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G026082P05LogY * q11EdgeS005G026082P05LogP6) / ((1 : Rat) - (q11EdgeS005G026082P05LogY ^ 2))))) = N3.frac (104802563481584515105060831784185233853313999144937219159000081915862233450708609079830727474970559517414632425350268412633985445150801862079000265512414586533473) (1646470796996368717750520128603801071779321388694012367631027939887500690573950020749004423266308311464085296126791531096137103851860923595834872194662400000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G026082P05LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1646470796996368717750520128603801071779321388694012367631027939887500690573950020749004423266308311464085296126791531096137103851860923595834872194662400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1646470796996368717750520128603801071779321388694012367631027939887500690573950020749004423266308311464085296126791531096137103851860923595834872194662400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((104802563481584515105060831784185233853313999144937219159000081915862233450708609079830727474970559517414632425350268412633985445150801862079000265512414586533473 : Int) * 1 + (0 : Int) * 1646470796996368717750520128603801071779321388694012367631027939887500690573950020749004423266308311464085296126791531096137103851860923595834872194662400000000000) * (1646470796996368717750520128603801071779321388694012367631027939887500690573950020749004423266308311464085296126791531096137103851860923595834872194662400000000000 : Int) = (104802563481584515105060831784185233853313999144937219159000081915862233450708609079830727474970559517414632425350268412633985445150801862079000265512414586533473 : Int) * 1646470796996368717750520128603801071779321388694012367631027939887500690573950020749004423266308311464085296126791531096137103851860923595834872194662400000000000 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G026082P05LogY * q11EdgeS005G026082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G026082P05LogY * q11EdgeS005G026082P05LogP6) / ((1 : Rat) - (q11EdgeS005G026082P05LogY ^ 2))))) + ((q11EdgeS005G026082P05LogK : Rat) * L2.lo)) = N3.frac (104802563481584515105060831784185233853313999144937219159000081915862233450708609079830727474970559517414632425350268412633985445150801862079000265512414586533473) (1646470796996368717750520128603801071779321388694012367631027939887500690573950020749004423266308311464085296126791531096137103851860923595834872194662400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (638969753298367826038680843498682905298751463312808538625465494117647311777008186476799186394508403120939250512923033073583332668896484375 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (21382737623329463866889871800049364568562615437584576203000362855681827150311039230506550951510497551481627222425864040209572777296895111634219119411200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (329294159399273743550104025720760214355864277738802473526205587977500138114790004149800884653261662292817059225358306219227420770372184719166974438932480000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((40672247728310168854998086342542546227793716622283820804776476884331598301207238502490172954370572311670507129280596972961662867735344168 : Int) * 21382737623329463866889871800049364568562615437584576203000362855681827150311039230506550951510497551481627222425864040209572777296895111634219119411200000000000 + (1465108327694478939869319245411384718514263630372505693707701535816365842519242456148852306734272557912670677023007150516840657209987929851803 : Int) * 638969753298367826038680843498682905298751463312808538625465494117647311777008186476799186394508403120939250512923033073583332668896484375) * (329294159399273743550104025720760214355864277738802473526205587977500138114790004149800884653261662292817059225358306219227420770372184719166974438932480000000000 : Int) = (20960512696316903066137502849826998118637832587658093162039336198645622056338929119110213444586779552867577532485648466237053941338780608334492295170111156742227 : Int) * 638969753298367826038680843498682905298751463312808538625465494117647311777008186476799186394508403120939250512923033073583332668896484375 * 21382737623329463866889871800049364568562615437584576203000362855681827150311039230506550951510497551481627222425864040209572777296895111634219119411200000000000 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G026082P05LogY * q11EdgeS005G026082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G026082P05LogY * q11EdgeS005G026082P05LogP6) / ((1 : Rat) - (q11EdgeS005G026082P05LogY ^ 2))))) = N3.frac (20960512696316903066137502849826998118637832587658093162039336198645622056338929119110213444586779552867577532485648466237053941338780608334492295170111156742227) (329294159399273743550104025720760214355864277738802473526205587977500138114790004149800884653261662292817059225358306219227420770372184719166974438932480000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (329294159399273743550104025720760214355864277738802473526205587977500138114790004149800884653261662292817059225358306219227420770372184719166974438932480000000000 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1171774140139 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (329294159399273743550104025720760214355864277738802473526205587977500138114790004149800884653261662292817059225358306219227420770372184719166974438932480000000000 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((20960512696316903066137502849826998118637832587658093162039336198645622056338929119110213444586779552867577532485648466237053941338780608334492295170111156742227 : Int) * 1171774140139 + (1 : Int) * 329294159399273743550104025720760214355864277738802473526205587977500138114790004149800884653261662292817059225358306219227420770372184719166974438932480000000000) * (329294159399273743550104025720760214355864277738802473526205587977500138114790004149800884653261662292817059225358306219227420770372184719166974438932480000000000 : Int) = (20960512696597924935556989871191708667507826806904931192842347423355348990356134938557976983084532842423936879214774191805643320146196086129676811962431156742227 : Int) * 329294159399273743550104025720760214355864277738802473526205587977500138114790004149800884653261662292817059225358306219227420770372184719166974438932480000000000 * 1171774140139 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G026082P05LogY * q11EdgeS005G026082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G026082P05LogY * q11EdgeS005G026082P05LogP6) / ((1 : Rat) - (q11EdgeS005G026082P05LogY ^ 2))))) + ((q11EdgeS005G026082P05LogUp - q11EdgeS005G026082P05LogDown) / q11EdgeS005G026082P05LogDown)) = N3.frac (20960512696597924935556989871191708667507826806904931192842347423355348990356134938557976983084532842423936879214774191805643320146196086129676811962431156742227) (329294159399273743550104025720760214355864277738802473526205587977500138114790004149800884653261662292817059225358306219227420770372184719166974438932480000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G026082P05LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (329294159399273743550104025720760214355864277738802473526205587977500138114790004149800884653261662292817059225358306219227420770372184719166974438932480000000000 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (329294159399273743550104025720760214355864277738802473526205587977500138114790004149800884653261662292817059225358306219227420770372184719166974438932480000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((20960512696597924935556989871191708667507826806904931192842347423355348990356134938557976983084532842423936879214774191805643320146196086129676811962431156742227 : Int) * 1 + (0 : Int) * 329294159399273743550104025720760214355864277738802473526205587977500138114790004149800884653261662292817059225358306219227420770372184719166974438932480000000000) * (329294159399273743550104025720760214355864277738802473526205587977500138114790004149800884653261662292817059225358306219227420770372184719166974438932480000000000 : Int) = (20960512696597924935556989871191708667507826806904931192842347423355348990356134938557976983084532842423936879214774191805643320146196086129676811962431156742227 : Int) * 329294159399273743550104025720760214355864277738802473526205587977500138114790004149800884653261662292817059225358306219227420770372184719166974438932480000000000 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G026082P05LogY * q11EdgeS005G026082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G026082P05LogY * q11EdgeS005G026082P05LogP6) / ((1 : Rat) - (q11EdgeS005G026082P05LogY ^ 2))))) + ((q11EdgeS005G026082P05LogUp - q11EdgeS005G026082P05LogDown) / q11EdgeS005G026082P05LogDown)) + ((q11EdgeS005G026082P05LogK : Rat) * L2.hi)) = N3.frac (20960512696597924935556989871191708667507826806904931192842347423355348990356134938557976983084532842423936879214774191805643320146196086129676811962431156742227) (329294159399273743550104025720760214355864277738802473526205587977500138114790004149800884653261662292817059225358306219227420770372184719166974438932480000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1646470796996368717750520128603801071779321388694012367631027939887500690573950020749004423266308311464085296126791531096137103851860923595834872194662400000000000 : Nat) := by decide +kernel
  have hInt113 : (69987051928 : Int) * 1646470796996368717750520128603801071779321388694012367631027939887500690573950020749004423266308311464085296126791531096137103851860923595834872194662400000000000 ≤ (104802563481584515105060831784185233853313999144937219159000081915862233450708609079830727474970559517414632425350268412633985445150801862079000265512414586533473 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (104802563481584515105060831784185233853313999144937219159000081915862233450708609079830727474970559517414632425350268412633985445150801862079000265512414586533473 : Int) * 1099511627776 < ((69987051928 : Int)+1) * 1646470796996368717750520128603801071779321388694012367631027939887500690573950020749004423266308311464085296126791531096137103851860923595834872194662400000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G026082P05LogY * q11EdgeS005G026082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G026082P05LogY * q11EdgeS005G026082P05LogP6) / ((1 : Rat) - (q11EdgeS005G026082P05LogY ^ 2))))) + ((q11EdgeS005G026082P05LogK : Rat) * L2.lo))) = N3.frac (69987051928) 1099511627776 := root129_rdn_cert (69987051928 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (329294159399273743550104025720760214355864277738802473526205587977500138114790004149800884653261662292817059225358306219227420770372184719166974438932480000000000 : Nat) := by decide +kernel
  have hInt117 : ((69987051930 : Int)-1) * 329294159399273743550104025720760214355864277738802473526205587977500138114790004149800884653261662292817059225358306219227420770372184719166974438932480000000000 < (20960512696597924935556989871191708667507826806904931192842347423355348990356134938557976983084532842423936879214774191805643320146196086129676811962431156742227 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (20960512696597924935556989871191708667507826806904931192842347423355348990356134938557976983084532842423936879214774191805643320146196086129676811962431156742227 : Int) * 1099511627776 ≤ (69987051930 : Int) * 329294159399273743550104025720760214355864277738802473526205587977500138114790004149800884653261662292817059225358306219227420770372184719166974438932480000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G026082P05LogY * q11EdgeS005G026082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G026082P05LogY * q11EdgeS005G026082P05LogP6) / ((1 : Rat) - (q11EdgeS005G026082P05LogY ^ 2))))) + ((q11EdgeS005G026082P05LogUp - q11EdgeS005G026082P05LogDown) / q11EdgeS005G026082P05LogDown)) + ((q11EdgeS005G026082P05LogK : Rat) * L2.hi))) = N3.frac (69987051930) 1099511627776 := root129_rup_cert (69987051930 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G026082P05LogPositive.lo = N3.frac (8748381491) (137438953472) := by simp only [q11EdgeS005G026082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G026082P05LogPositive.hi = N3.frac (34993525965) (549755813888) := by simp only [q11EdgeS005G026082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (69987051928 : Int) * 137438953472 = (8748381491 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G026082P05LogY * q11EdgeS005G026082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G026082P05LogY * q11EdgeS005G026082P05LogP6) / ((1 : Rat) - (q11EdgeS005G026082P05LogY ^ 2))))) + ((q11EdgeS005G026082P05LogK : Rat) * L2.lo))) = q11EdgeS005G026082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (69987051930 : Int) * 549755813888 = (34993525965 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G026082P05LogY * q11EdgeS005G026082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G026082P05LogY * q11EdgeS005G026082P05LogP6) / ((1 : Rat) - (q11EdgeS005G026082P05LogY ^ 2))))) + ((q11EdgeS005G026082P05LogUp - q11EdgeS005G026082P05LogDown) / q11EdgeS005G026082P05LogDown)) + ((q11EdgeS005G026082P05LogK : Rat) * L2.hi))) = q11EdgeS005G026082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G026082P05LogValue : QI := ⟨((8748381491 : Rat) / 137438953472), ((34993525965 : Rat) / 549755813888)⟩
theorem q11EdgeS005G026082P05LogValue_exact : logI q11EdgeS005G026082P05LogArgument = q11EdgeS005G026082P05LogValue := by
  refine q11LogI082_exact q11EdgeS005G026082P05LogArgument q11EdgeS005G026082P05LogK q11EdgeS005G026082P05LogPositive q11EdgeS005G026082P05LogValue q11EdgeS005G026082P05LogK_exact q11EdgeS005G026082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G026082P05LogArgument = N3.frac (37171741031566084910120645522745893460885449) (34879385104058013817584622604728662006250000) := by simp only [q11EdgeS005G026082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (34879385104058013817584622604728662006250000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 34879385104058013817584622604728662006250000 < (37171741031566084910120645522745893460885449 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G026082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G026082P05LogPositive.lo = N3.frac (8748381491) (137438953472) := by simp only [q11EdgeS005G026082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G026082P05LogPositive.hi = N3.frac (34993525965) (549755813888) := by simp only [q11EdgeS005G026082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G026082P05LogValue.lo = N3.frac (8748381491) (137438953472) := by simp only [q11EdgeS005G026082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G026082P05LogValue.hi = N3.frac (34993525965) (549755813888) := by simp only [q11EdgeS005G026082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (8748381491 : Int) * 137438953472 = (8748381491 : Int) * 137438953472 := by decide +kernel
  have hBridge16 : q11EdgeS005G026082P05LogPositive.lo = q11EdgeS005G026082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (34993525965 : Int) * 549755813888 = (34993525965 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G026082P05LogPositive.hi = q11EdgeS005G026082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G026082P05AtanMagnitude : Rat := ((4456830270945813652643 : Rat) / 4160337121862500000000)
def q11EdgeS005G026082P05AtanReduced : Rat := ((4160337121862500000000 : Rat) / 4456830270945813652643)
def q11EdgeS005G026082P05AtanRatio : Rat := ((3270857674612559042071 : Rat) / 30308332449370754610572)
def q11EdgeS005G026082P05AtanDown : Rat := ((118658657715 : Rat) / 1099511627776)
def q11EdgeS005G026082P05AtanUp : Rat := ((29664664429 : Rat) / 274877906944)
def q11EdgeS005G026082P05AtanIndex : Nat := 3
theorem q11EdgeS005G026082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G026082P05AtanArgument = q11EdgeS005G026082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS005G026082P05AtanArgument = N3.frac (-4456830270945813652643) (4160337121862500000000) := by simp only [q11EdgeS005G026082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (4160337121862500000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-4456830270945813652643 : Int) * 1 < (0 : Int) * 4160337121862500000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G026082P05AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G026082P05AtanArgument) = N3.frac (4456830270945813652643) (4160337121862500000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-4456830270945813652643) (4160337121862500000000))
  have hBridge8 : q11EdgeS005G026082P05AtanMagnitude = N3.frac (4456830270945813652643) (4160337121862500000000) := by simp only [q11EdgeS005G026082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (4160337121862500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (4160337121862500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4456830270945813652643 : Int) * 4160337121862500000000 = (4456830270945813652643 : Int) * 4160337121862500000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G026082P05AtanArgument) = q11EdgeS005G026082P05AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G026082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS005G026082P05AtanMagnitude = q11EdgeS005G026082P05AtanReduced := by
  have hBridge1 : q11EdgeS005G026082P05AtanMagnitude = N3.frac (4456830270945813652643) (4160337121862500000000) := by simp only [q11EdgeS005G026082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (4160337121862500000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 4160337121862500000000 < (4456830270945813652643 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G026082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4160337121862500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4456830270945813652643 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (4456830270945813652643 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 4160337121862500000000 * (4456830270945813652643 : Int) = (4160337121862500000000 : Int) * 1 * (4456830270945813652643 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G026082P05AtanMagnitude) = N3.frac (4160337121862500000000) (4456830270945813652643) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G026082P05AtanReduced = N3.frac (4160337121862500000000) (4456830270945813652643) := by simp only [q11EdgeS005G026082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (4456830270945813652643 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (4456830270945813652643 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (4160337121862500000000 : Int) * 4456830270945813652643 = (4160337121862500000000 : Int) * 4456830270945813652643 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G026082P05AtanMagnitude) = q11EdgeS005G026082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G026082P05AtanIndex_exact : atIdx q11EdgeS005G026082P05AtanReduced = q11EdgeS005G026082P05AtanIndex := by
  have hBridge1 : q11EdgeS005G026082P05AtanReduced = N3.frac (4160337121862500000000) (4456830270945813652643) := by simp only [q11EdgeS005G026082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (4456830270945813652643 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 4456830270945813652643 ≤ (4160337121862500000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G026082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (4456830270945813652643 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 4456830270945813652643 ≤ (4160337121862500000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G026082P05AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (4456830270945813652643 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 4456830270945813652643 ≤ (4160337121862500000000 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G026082P05AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G026082P05AtanIndex]
theorem q11EdgeS005G026082P05AtanRatio_exact : (q11EdgeS005G026082P05AtanReduced - (q11EdgeS005G026082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS005G026082P05AtanReduced * ((q11EdgeS005G026082P05AtanIndex : Rat) / 4)) = q11EdgeS005G026082P05AtanRatio := by
  have hBridge1 : q11EdgeS005G026082P05AtanReduced = N3.frac (4160337121862500000000) (4456830270945813652643) := by simp only [q11EdgeS005G026082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G026082P05AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G026082P05AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G026082P05AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G026082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4456830270945813652643 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (17827321083783254610572 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((4160337121862500000000 : Int) * 4 - (3 : Int) * 4456830270945813652643) * (17827321083783254610572 : Int) = (3270857674612559042071 : Int) * 4456830270945813652643 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G026082P05AtanReduced - ((q11EdgeS005G026082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (3270857674612559042071) (17827321083783254610572) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4456830270945813652643 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4456830270945813652643 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4160337121862500000000 : Int) * (3 : Int) * (4456830270945813652643 : Int) = (3120252841396875000000 : Int) * 4456830270945813652643 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G026082P05AtanReduced * ((q11EdgeS005G026082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (3120252841396875000000) (4456830270945813652643) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (4456830270945813652643 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4456830270945813652643 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 4456830270945813652643 + (3120252841396875000000 : Int) * 1) * (4456830270945813652643 : Int) = (7577083112342688652643 : Int) * 1 * 4456830270945813652643 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G026082P05AtanReduced * ((q11EdgeS005G026082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (7577083112342688652643) (4456830270945813652643) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (17827321083783254610572 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (4456830270945813652643 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (30308332449370754610572 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (7577083112342688652643 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (3270857674612559042071 : Int) * 4456830270945813652643 * (30308332449370754610572 : Int) = (3270857674612559042071 : Int) * 17827321083783254610572 * (7577083112342688652643 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G026082P05AtanReduced - ((q11EdgeS005G026082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G026082P05AtanReduced * ((q11EdgeS005G026082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3270857674612559042071) (30308332449370754610572) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G026082P05AtanRatio = N3.frac (3270857674612559042071) (30308332449370754610572) := by simp only [q11EdgeS005G026082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (30308332449370754610572 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (30308332449370754610572 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (3270857674612559042071 : Int) * 30308332449370754610572 = (3270857674612559042071 : Int) * 30308332449370754610572 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G026082P05AtanReduced - ((q11EdgeS005G026082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G026082P05AtanReduced * ((q11EdgeS005G026082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G026082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G026082P05AtanDown_exact : rdn q11EdgeS005G026082P05AtanRatio = q11EdgeS005G026082P05AtanDown := by
  have hBridge1 : q11EdgeS005G026082P05AtanRatio = N3.frac (3270857674612559042071) (30308332449370754610572) := by simp only [q11EdgeS005G026082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (30308332449370754610572 : Nat) := by decide +kernel
  have hInt3 : (118658657715 : Int) * 30308332449370754610572 ≤ (3270857674612559042071 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (3270857674612559042071 : Int) * 1099511627776 < ((118658657715 : Int)+1) * 30308332449370754610572 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G026082P05AtanRatio) = N3.frac (118658657715) 1099511627776 := root129_rdn_cert (118658657715 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G026082P05AtanDown = N3.frac (118658657715) (1099511627776) := by simp only [q11EdgeS005G026082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (118658657715 : Int) * 1099511627776 = (118658657715 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G026082P05AtanRatio) = q11EdgeS005G026082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G026082P05AtanUp_exact : rup q11EdgeS005G026082P05AtanRatio = q11EdgeS005G026082P05AtanUp := by
  have hBridge1 : q11EdgeS005G026082P05AtanRatio = N3.frac (3270857674612559042071) (30308332449370754610572) := by simp only [q11EdgeS005G026082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (30308332449370754610572 : Nat) := by decide +kernel
  have hInt3 : ((118658657716 : Int)-1) * 30308332449370754610572 < (3270857674612559042071 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (3270857674612559042071 : Int) * 1099511627776 ≤ (118658657716 : Int) * 30308332449370754610572 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G026082P05AtanRatio) = N3.frac (118658657716) 1099511627776 := root129_rup_cert (118658657716 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G026082P05AtanUp = N3.frac (29664664429) (274877906944) := by simp only [q11EdgeS005G026082P05AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (118658657716 : Int) * 274877906944 = (29664664429 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G026082P05AtanRatio) = q11EdgeS005G026082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G026082P05AtanH0 : Rat := ((198066679727790584869226189933331242610676643047735145198623374023504602658185397355164124013283362456124810079706925234177 : Rat) / (77 * 2 ^ 400))
def q11EdgeS005G026082P05AtanH1 : Rat := ((163331160238052512398586680512335607841594921118232923067346435045835157172578156451983357312152757 : Rat) / (231 * 2 ^ 320))
def q11EdgeS005G026082P05AtanH2 : Rat := ((134925601474958486005174104686825595745979679021063767317773266081128717877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS005G026082P05AtanH3 : Rat := ((15932277092139959073251621925824855637736463800311 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G026082P05AtanH4 : Rat := ((13171465122304391160576911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G026082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G026082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G026082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G026082P05AtanP1 : Rat := ((14079877050725529021225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G026082P05AtanP2 : Rat := ((198242937763547421330636073133139706500500625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G026082P05AtanP3 : Rat := ((2791236189885380668780258459091304425247098933816648238428750765625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G026082P05AtanP4 : Rat := ((39300262373121736269728151052784697866027109659882533308398629815130698381133375625390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G026082P05AtanP5 : Rat := ((553342862274808752253754712810585054105214911131409381475632757225220381848894846748881248246326182414541015625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G026082P05AtanP6 : Rat := ((7790999467725856849264858728227827669985718455681490727034903598580400616123653311130589634368462947996522915011441656524023681640625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G026082P05AtanH6_exact : hsum (-q11EdgeS005G026082P05AtanDown ^ 2) 6 0 = q11EdgeS005G026082P05AtanH6 := by
  have hBridge1 : q11EdgeS005G026082P05AtanDown = N3.frac (118658657715) (1099511627776) := by simp only [q11EdgeS005G026082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (118658657715 : Int) * (118658657715 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14079877050725529021225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G026082P05AtanDown * q11EdgeS005G026082P05AtanDown) = N3.frac (14079877050725529021225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P05AtanDown ^ 2) = (q11EdgeS005G026082P05AtanDown * q11EdgeS005G026082P05AtanDown) := pow_two q11EdgeS005G026082P05AtanDown
  have hBridge8 : (q11EdgeS005G026082P05AtanDown ^ 2) = N3.frac (14079877050725529021225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082P05AtanDown ^ 2)) = N3.frac (-14079877050725529021225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14079877050725529021225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082P05AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G026082P05AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G026082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G026082P05AtanH5_exact : hsum (-q11EdgeS005G026082P05AtanDown ^ 2) 5 1 = q11EdgeS005G026082P05AtanH5 := by
  have hBridge1 : q11EdgeS005G026082P05AtanDown = N3.frac (118658657715) (1099511627776) := by simp only [q11EdgeS005G026082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (118658657715 : Int) * (118658657715 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14079877050725529021225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G026082P05AtanDown * q11EdgeS005G026082P05AtanDown) = N3.frac (14079877050725529021225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P05AtanDown ^ 2) = (q11EdgeS005G026082P05AtanDown * q11EdgeS005G026082P05AtanDown) := pow_two q11EdgeS005G026082P05AtanDown
  have hBridge8 : (q11EdgeS005G026082P05AtanDown ^ 2) = N3.frac (14079877050725529021225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082P05AtanDown ^ 2)) = N3.frac (-14079877050725529021225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14079877050725529021225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082P05AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G026082P05AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G026082P05AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G026082P05AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-14079877050725529021225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G026082P05AtanDown ^ 2)) * q11EdgeS005G026082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G026082P05AtanDown ^ 2)) * q11EdgeS005G026082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G026082P05AtanDown ^ 2)) * q11EdgeS005G026082P05AtanH6)) = q11EdgeS005G026082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G026082P05AtanDown ^ 2) 5 0 q11EdgeS005G026082P05AtanH6 q11EdgeS005G026082P05AtanH5 q11EdgeS005G026082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_38cf3214bfcb713d : q11EdgeS005G026082P05AtanH4 = N3.frac (13171465122304391160576911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G026082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P05AtanH4_exact : hsum (-q11EdgeS005G026082P05AtanDown ^ 2) 4 2 = q11EdgeS005G026082P05AtanH4 := by
  have hBridge1 : q11EdgeS005G026082P05AtanDown = N3.frac (118658657715) (1099511627776) := by simp only [q11EdgeS005G026082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (118658657715 : Int) * (118658657715 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14079877050725529021225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G026082P05AtanDown * q11EdgeS005G026082P05AtanDown) = N3.frac (14079877050725529021225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P05AtanDown ^ 2) = (q11EdgeS005G026082P05AtanDown * q11EdgeS005G026082P05AtanDown) := pow_two q11EdgeS005G026082P05AtanDown
  have hBridge8 : (q11EdgeS005G026082P05AtanDown ^ 2) = N3.frac (14079877050725529021225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082P05AtanDown ^ 2)) = N3.frac (-14079877050725529021225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14079877050725529021225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082P05AtanH4 = N3.frac (13171465122304391160576911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_38cf3214bfcb713d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G026082P05AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G026082P05AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-14079877050725529021225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-14079877050725529021225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G026082P05AtanDown ^ 2)) * q11EdgeS005G026082P05AtanH5) = N3.frac (-14079877050725529021225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-14079877050725529021225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13171465122304391160576911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G026082P05AtanDown ^ 2)) * q11EdgeS005G026082P05AtanH5)) = N3.frac (13171465122304391160576911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13171465122304391160576911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13171465122304391160576911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G026082P05AtanDown ^ 2)) * q11EdgeS005G026082P05AtanH5)) = q11EdgeS005G026082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G026082P05AtanDown ^ 2) 4 1 q11EdgeS005G026082P05AtanH5 q11EdgeS005G026082P05AtanH4 q11EdgeS005G026082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5e5a7c9fa328144d : q11EdgeS005G026082P05AtanH3 = N3.frac (15932277092139959073251621925824855637736463800311) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G026082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P05AtanH3_exact : hsum (-q11EdgeS005G026082P05AtanDown ^ 2) 3 3 = q11EdgeS005G026082P05AtanH3 := by
  have hBridge1 : q11EdgeS005G026082P05AtanDown = N3.frac (118658657715) (1099511627776) := by simp only [q11EdgeS005G026082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (118658657715 : Int) * (118658657715 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14079877050725529021225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G026082P05AtanDown * q11EdgeS005G026082P05AtanDown) = N3.frac (14079877050725529021225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P05AtanDown ^ 2) = (q11EdgeS005G026082P05AtanDown * q11EdgeS005G026082P05AtanDown) := pow_two q11EdgeS005G026082P05AtanDown
  have hBridge8 : (q11EdgeS005G026082P05AtanDown ^ 2) = N3.frac (14079877050725529021225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082P05AtanDown ^ 2)) = N3.frac (-14079877050725529021225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14079877050725529021225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082P05AtanH3 = N3.frac (15932277092139959073251621925824855637736463800311) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5e5a7c9fa328144d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G026082P05AtanH4 = N3.frac (13171465122304391160576911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_38cf3214bfcb713d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-14079877050725529021225 : Int) * (13171465122304391160576911 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-20605845499996146712701604864893939782684881775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G026082P05AtanDown ^ 2)) * q11EdgeS005G026082P05AtanH4) = N3.frac (-20605845499996146712701604864893939782684881775) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-20605845499996146712701604864893939782684881775 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15932277092139959073251621925824855637736463800311 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G026082P05AtanDown ^ 2)) * q11EdgeS005G026082P05AtanH4)) = N3.frac (15932277092139959073251621925824855637736463800311) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15932277092139959073251621925824855637736463800311 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15932277092139959073251621925824855637736463800311 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G026082P05AtanDown ^ 2)) * q11EdgeS005G026082P05AtanH4)) = q11EdgeS005G026082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G026082P05AtanDown ^ 2) 3 2 q11EdgeS005G026082P05AtanH4 q11EdgeS005G026082P05AtanH3 q11EdgeS005G026082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ca3762d8315d8da1 : q11EdgeS005G026082P05AtanH2 = N3.frac (134925601474958486005174104686825595745979679021063767317773266081128717877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G026082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P05AtanH2_exact : hsum (-q11EdgeS005G026082P05AtanDown ^ 2) 2 4 = q11EdgeS005G026082P05AtanH2 := by
  have hBridge1 : q11EdgeS005G026082P05AtanDown = N3.frac (118658657715) (1099511627776) := by simp only [q11EdgeS005G026082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (118658657715 : Int) * (118658657715 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14079877050725529021225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G026082P05AtanDown * q11EdgeS005G026082P05AtanDown) = N3.frac (14079877050725529021225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P05AtanDown ^ 2) = (q11EdgeS005G026082P05AtanDown * q11EdgeS005G026082P05AtanDown) := pow_two q11EdgeS005G026082P05AtanDown
  have hBridge8 : (q11EdgeS005G026082P05AtanDown ^ 2) = N3.frac (14079877050725529021225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082P05AtanDown ^ 2)) = N3.frac (-14079877050725529021225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14079877050725529021225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082P05AtanH2 = N3.frac (134925601474958486005174104686825595745979679021063767317773266081128717877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ca3762d8315d8da1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G026082P05AtanH3 = N3.frac (15932277092139959073251621925824855637736463800311) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5e5a7c9fa328144d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-14079877050725529021225 : Int) * (15932277092139959073251621925824855637736463800311 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-224324502595421474547960574075825994547316207671778491518082283680600975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G026082P05AtanDown ^ 2)) * q11EdgeS005G026082P05AtanH3) = N3.frac (-224324502595421474547960574075825994547316207671778491518082283680600975) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-224324502595421474547960574075825994547316207671778491518082283680600975 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (134925601474958486005174104686825595745979679021063767317773266081128717877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G026082P05AtanDown ^ 2)) * q11EdgeS005G026082P05AtanH3)) = N3.frac (134925601474958486005174104686825595745979679021063767317773266081128717877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (134925601474958486005174104686825595745979679021063767317773266081128717877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (134925601474958486005174104686825595745979679021063767317773266081128717877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G026082P05AtanDown ^ 2)) * q11EdgeS005G026082P05AtanH3)) = q11EdgeS005G026082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G026082P05AtanDown ^ 2) 2 3 q11EdgeS005G026082P05AtanH3 q11EdgeS005G026082P05AtanH2 q11EdgeS005G026082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ddf6a30a25ec975f : q11EdgeS005G026082P05AtanH1 = N3.frac (163331160238052512398586680512335607841594921118232923067346435045835157172578156451983357312152757) (((231 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G026082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P05AtanH1_exact : hsum (-q11EdgeS005G026082P05AtanDown ^ 2) 1 5 = q11EdgeS005G026082P05AtanH1 := by
  have hBridge1 : q11EdgeS005G026082P05AtanDown = N3.frac (118658657715) (1099511627776) := by simp only [q11EdgeS005G026082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (118658657715 : Int) * (118658657715 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14079877050725529021225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G026082P05AtanDown * q11EdgeS005G026082P05AtanDown) = N3.frac (14079877050725529021225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P05AtanDown ^ 2) = (q11EdgeS005G026082P05AtanDown * q11EdgeS005G026082P05AtanDown) := pow_two q11EdgeS005G026082P05AtanDown
  have hBridge8 : (q11EdgeS005G026082P05AtanDown ^ 2) = N3.frac (14079877050725529021225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082P05AtanDown ^ 2)) = N3.frac (-14079877050725529021225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14079877050725529021225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082P05AtanH1 = N3.frac (163331160238052512398586680512335607841594921118232923067346435045835157172578156451983357312152757) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ddf6a30a25ec975f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G026082P05AtanH2 = N3.frac (134925601474958486005174104686825595745979679021063767317773266081128717877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ca3762d8315d8da1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-14079877050725529021225 : Int) * (134925601474958486005174104686825595745979679021063767317773266081128717877 : Int) * (((77 * 2 ^ 320 : Nat) : Int) : Int) = (-379947175952521315276663620906634994271109034409780072858589585491920570843721966594907793987865 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G026082P05AtanDown ^ 2)) * q11EdgeS005G026082P05AtanH2) = N3.frac (-379947175952521315276663620906634994271109034409780072858589585491920570843721966594907793987865) (((77 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 320 : Nat) : Int) + (-379947175952521315276663620906634994271109034409780072858589585491920570843721966594907793987865 : Int) * 3) * (((231 * 2 ^ 320 : Nat) : Int) : Int) = (163331160238052512398586680512335607841594921118232923067346435045835157172578156451983357312152757 : Int) * 3 * ((77 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G026082P05AtanDown ^ 2)) * q11EdgeS005G026082P05AtanH2)) = N3.frac (163331160238052512398586680512335607841594921118232923067346435045835157172578156451983357312152757) (((231 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (163331160238052512398586680512335607841594921118232923067346435045835157172578156451983357312152757 : Int) * ((231 * 2 ^ 320 : Nat) : Int) = (163331160238052512398586680512335607841594921118232923067346435045835157172578156451983357312152757 : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G026082P05AtanDown ^ 2)) * q11EdgeS005G026082P05AtanH2)) = q11EdgeS005G026082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G026082P05AtanDown ^ 2) 1 4 q11EdgeS005G026082P05AtanH2 q11EdgeS005G026082P05AtanH1 q11EdgeS005G026082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_667ead547eb711a2 : q11EdgeS005G026082P05AtanH0 = N3.frac (198066679727790584869226189933331242610676643047735145198623374023504602658185397355164124013283362456124810079706925234177) (((77 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G026082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P05AtanH0_exact : hsum (-q11EdgeS005G026082P05AtanDown ^ 2) 0 6 = q11EdgeS005G026082P05AtanH0 := by
  have hBridge1 : q11EdgeS005G026082P05AtanDown = N3.frac (118658657715) (1099511627776) := by simp only [q11EdgeS005G026082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (118658657715 : Int) * (118658657715 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14079877050725529021225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G026082P05AtanDown * q11EdgeS005G026082P05AtanDown) = N3.frac (14079877050725529021225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P05AtanDown ^ 2) = (q11EdgeS005G026082P05AtanDown * q11EdgeS005G026082P05AtanDown) := pow_two q11EdgeS005G026082P05AtanDown
  have hBridge8 : (q11EdgeS005G026082P05AtanDown ^ 2) = N3.frac (14079877050725529021225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082P05AtanDown ^ 2)) = N3.frac (-14079877050725529021225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14079877050725529021225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082P05AtanH0 = N3.frac (198066679727790584869226189933331242610676643047735145198623374023504602658185397355164124013283362456124810079706925234177) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_667ead547eb711a2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G026082P05AtanH1 = N3.frac (163331160238052512398586680512335607841594921118232923067346435045835157172578156451983357312152757) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ddf6a30a25ec975f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-14079877050725529021225 : Int) * (163331160238052512398586680512335607841594921118232923067346435045835157172578156451983357312152757 : Int) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (-766560884901376534279586310900671712710703000115065289337396430125264237111374631318568189287250564439734162194631755775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G026082P05AtanDown ^ 2)) * q11EdgeS005G026082P05AtanH1) = N3.frac (-766560884901376534279586310900671712710703000115065289337396430125264237111374631318568189287250564439734162194631755775) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 400 : Nat) : Int) + (-766560884901376534279586310900671712710703000115065289337396430125264237111374631318568189287250564439734162194631755775 : Int) * 1) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (198066679727790584869226189933331242610676643047735145198623374023504602658185397355164124013283362456124810079706925234177 : Int) * 1 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G026082P05AtanDown ^ 2)) * q11EdgeS005G026082P05AtanH1)) = N3.frac (198066679727790584869226189933331242610676643047735145198623374023504602658185397355164124013283362456124810079706925234177) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (198066679727790584869226189933331242610676643047735145198623374023504602658185397355164124013283362456124810079706925234177 : Int) * ((77 * 2 ^ 400 : Nat) : Int) = (198066679727790584869226189933331242610676643047735145198623374023504602658185397355164124013283362456124810079706925234177 : Int) * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G026082P05AtanDown ^ 2)) * q11EdgeS005G026082P05AtanH1)) = q11EdgeS005G026082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G026082P05AtanDown ^ 2) 0 5 q11EdgeS005G026082P05AtanH1 q11EdgeS005G026082P05AtanH0 q11EdgeS005G026082P05AtanH1_exact hBridge33
theorem q11EdgeS005G026082P05AtanP0_exact : (q11EdgeS005G026082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G026082P05AtanP0 := by
  have hBridge1 : q11EdgeS005G026082P05AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G026082P05AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G026082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ad87cbf8e8c9928b : q11EdgeS005G026082P05AtanP1 = N3.frac (14079877050725529021225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G026082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P05AtanP1_exact : (q11EdgeS005G026082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G026082P05AtanP1 := by
  have hBridge1 : q11EdgeS005G026082P05AtanP1 = N3.frac (14079877050725529021225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ad87cbf8e8c9928b
  have hBridge2 : q11EdgeS005G026082P05AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G026082P05AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082P05AtanDown = N3.frac (118658657715) (1099511627776) := by simp only [q11EdgeS005G026082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (118658657715 : Int) * (118658657715 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14079877050725529021225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G026082P05AtanDown * q11EdgeS005G026082P05AtanDown) = N3.frac (14079877050725529021225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P05AtanDown ^ 2) = (q11EdgeS005G026082P05AtanDown * q11EdgeS005G026082P05AtanDown) := pow_two q11EdgeS005G026082P05AtanDown
  have hBridge10 : (q11EdgeS005G026082P05AtanDown ^ 2) = N3.frac (14079877050725529021225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (14079877050725529021225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14079877050725529021225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G026082P05AtanP0 * (q11EdgeS005G026082P05AtanDown ^ 2)) = N3.frac (14079877050725529021225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14079877050725529021225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (14079877050725529021225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082P05AtanP0 * (q11EdgeS005G026082P05AtanDown ^ 2)) = q11EdgeS005G026082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P05AtanDown ^ 2) 0 q11EdgeS005G026082P05AtanP0 q11EdgeS005G026082P05AtanP1 q11EdgeS005G026082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_072473d62a7034c5 : q11EdgeS005G026082P05AtanP2 = N3.frac (198242937763547421330636073133139706500500625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G026082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P05AtanP2_exact : (q11EdgeS005G026082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G026082P05AtanP2 := by
  have hBridge1 : q11EdgeS005G026082P05AtanP2 = N3.frac (198242937763547421330636073133139706500500625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_072473d62a7034c5
  have hBridge2 : q11EdgeS005G026082P05AtanP1 = N3.frac (14079877050725529021225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ad87cbf8e8c9928b
  have hBridge3 : q11EdgeS005G026082P05AtanDown = N3.frac (118658657715) (1099511627776) := by simp only [q11EdgeS005G026082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (118658657715 : Int) * (118658657715 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14079877050725529021225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G026082P05AtanDown * q11EdgeS005G026082P05AtanDown) = N3.frac (14079877050725529021225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P05AtanDown ^ 2) = (q11EdgeS005G026082P05AtanDown * q11EdgeS005G026082P05AtanDown) := pow_two q11EdgeS005G026082P05AtanDown
  have hBridge10 : (q11EdgeS005G026082P05AtanDown ^ 2) = N3.frac (14079877050725529021225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14079877050725529021225 : Int) * (14079877050725529021225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (198242937763547421330636073133139706500500625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G026082P05AtanP1 * (q11EdgeS005G026082P05AtanDown ^ 2)) = N3.frac (198242937763547421330636073133139706500500625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (198242937763547421330636073133139706500500625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (198242937763547421330636073133139706500500625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082P05AtanP1 * (q11EdgeS005G026082P05AtanDown ^ 2)) = q11EdgeS005G026082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P05AtanDown ^ 2) 1 q11EdgeS005G026082P05AtanP1 q11EdgeS005G026082P05AtanP2 q11EdgeS005G026082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_72a90ce22006fc96 : q11EdgeS005G026082P05AtanP3 = N3.frac (2791236189885380668780258459091304425247098933816648238428750765625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G026082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P05AtanP3_exact : (q11EdgeS005G026082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G026082P05AtanP3 := by
  have hBridge1 : q11EdgeS005G026082P05AtanP3 = N3.frac (2791236189885380668780258459091304425247098933816648238428750765625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_72a90ce22006fc96
  have hBridge2 : q11EdgeS005G026082P05AtanP2 = N3.frac (198242937763547421330636073133139706500500625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_072473d62a7034c5
  have hBridge3 : q11EdgeS005G026082P05AtanDown = N3.frac (118658657715) (1099511627776) := by simp only [q11EdgeS005G026082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (118658657715 : Int) * (118658657715 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14079877050725529021225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G026082P05AtanDown * q11EdgeS005G026082P05AtanDown) = N3.frac (14079877050725529021225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P05AtanDown ^ 2) = (q11EdgeS005G026082P05AtanDown * q11EdgeS005G026082P05AtanDown) := pow_two q11EdgeS005G026082P05AtanDown
  have hBridge10 : (q11EdgeS005G026082P05AtanDown ^ 2) = N3.frac (14079877050725529021225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (198242937763547421330636073133139706500500625 : Int) * (14079877050725529021225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2791236189885380668780258459091304425247098933816648238428750765625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G026082P05AtanP2 * (q11EdgeS005G026082P05AtanDown ^ 2)) = N3.frac (2791236189885380668780258459091304425247098933816648238428750765625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2791236189885380668780258459091304425247098933816648238428750765625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2791236189885380668780258459091304425247098933816648238428750765625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082P05AtanP2 * (q11EdgeS005G026082P05AtanDown ^ 2)) = q11EdgeS005G026082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P05AtanDown ^ 2) 2 q11EdgeS005G026082P05AtanP2 q11EdgeS005G026082P05AtanP3 q11EdgeS005G026082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e5558711bb99d905 : q11EdgeS005G026082P05AtanP4 = N3.frac (39300262373121736269728151052784697866027109659882533308398629815130698381133375625390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G026082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P05AtanP4_exact : (q11EdgeS005G026082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G026082P05AtanP4 := by
  have hBridge1 : q11EdgeS005G026082P05AtanP4 = N3.frac (39300262373121736269728151052784697866027109659882533308398629815130698381133375625390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e5558711bb99d905
  have hBridge2 : q11EdgeS005G026082P05AtanP3 = N3.frac (2791236189885380668780258459091304425247098933816648238428750765625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_72a90ce22006fc96
  have hBridge3 : q11EdgeS005G026082P05AtanDown = N3.frac (118658657715) (1099511627776) := by simp only [q11EdgeS005G026082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (118658657715 : Int) * (118658657715 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14079877050725529021225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G026082P05AtanDown * q11EdgeS005G026082P05AtanDown) = N3.frac (14079877050725529021225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P05AtanDown ^ 2) = (q11EdgeS005G026082P05AtanDown * q11EdgeS005G026082P05AtanDown) := pow_two q11EdgeS005G026082P05AtanDown
  have hBridge10 : (q11EdgeS005G026082P05AtanDown ^ 2) = N3.frac (14079877050725529021225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2791236189885380668780258459091304425247098933816648238428750765625 : Int) * (14079877050725529021225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (39300262373121736269728151052784697866027109659882533308398629815130698381133375625390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G026082P05AtanP3 * (q11EdgeS005G026082P05AtanDown ^ 2)) = N3.frac (39300262373121736269728151052784697866027109659882533308398629815130698381133375625390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (39300262373121736269728151052784697866027109659882533308398629815130698381133375625390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (39300262373121736269728151052784697866027109659882533308398629815130698381133375625390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082P05AtanP3 * (q11EdgeS005G026082P05AtanDown ^ 2)) = q11EdgeS005G026082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P05AtanDown ^ 2) 3 q11EdgeS005G026082P05AtanP3 q11EdgeS005G026082P05AtanP4 q11EdgeS005G026082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_21a1d4733647e48a : q11EdgeS005G026082P05AtanP5 = N3.frac (553342862274808752253754712810585054105214911131409381475632757225220381848894846748881248246326182414541015625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G026082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P05AtanP5_exact : (q11EdgeS005G026082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G026082P05AtanP5 := by
  have hBridge1 : q11EdgeS005G026082P05AtanP5 = N3.frac (553342862274808752253754712810585054105214911131409381475632757225220381848894846748881248246326182414541015625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_21a1d4733647e48a
  have hBridge2 : q11EdgeS005G026082P05AtanP4 = N3.frac (39300262373121736269728151052784697866027109659882533308398629815130698381133375625390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e5558711bb99d905
  have hBridge3 : q11EdgeS005G026082P05AtanDown = N3.frac (118658657715) (1099511627776) := by simp only [q11EdgeS005G026082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (118658657715 : Int) * (118658657715 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14079877050725529021225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G026082P05AtanDown * q11EdgeS005G026082P05AtanDown) = N3.frac (14079877050725529021225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P05AtanDown ^ 2) = (q11EdgeS005G026082P05AtanDown * q11EdgeS005G026082P05AtanDown) := pow_two q11EdgeS005G026082P05AtanDown
  have hBridge10 : (q11EdgeS005G026082P05AtanDown ^ 2) = N3.frac (14079877050725529021225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (39300262373121736269728151052784697866027109659882533308398629815130698381133375625390625 : Int) * (14079877050725529021225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (553342862274808752253754712810585054105214911131409381475632757225220381848894846748881248246326182414541015625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G026082P05AtanP4 * (q11EdgeS005G026082P05AtanDown ^ 2)) = N3.frac (553342862274808752253754712810585054105214911131409381475632757225220381848894846748881248246326182414541015625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (553342862274808752253754712810585054105214911131409381475632757225220381848894846748881248246326182414541015625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (553342862274808752253754712810585054105214911131409381475632757225220381848894846748881248246326182414541015625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082P05AtanP4 * (q11EdgeS005G026082P05AtanDown ^ 2)) = q11EdgeS005G026082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P05AtanDown ^ 2) 4 q11EdgeS005G026082P05AtanP4 q11EdgeS005G026082P05AtanP5 q11EdgeS005G026082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_884d771b0040ada8 : q11EdgeS005G026082P05AtanP6 = N3.frac (7790999467725856849264858728227827669985718455681490727034903598580400616123653311130589634368462947996522915011441656524023681640625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G026082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P05AtanP6_exact : (q11EdgeS005G026082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G026082P05AtanP6 := by
  have hBridge1 : q11EdgeS005G026082P05AtanP6 = N3.frac (7790999467725856849264858728227827669985718455681490727034903598580400616123653311130589634368462947996522915011441656524023681640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_884d771b0040ada8
  have hBridge2 : q11EdgeS005G026082P05AtanP5 = N3.frac (553342862274808752253754712810585054105214911131409381475632757225220381848894846748881248246326182414541015625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_21a1d4733647e48a
  have hBridge3 : q11EdgeS005G026082P05AtanDown = N3.frac (118658657715) (1099511627776) := by simp only [q11EdgeS005G026082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (118658657715 : Int) * (118658657715 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14079877050725529021225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G026082P05AtanDown * q11EdgeS005G026082P05AtanDown) = N3.frac (14079877050725529021225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P05AtanDown ^ 2) = (q11EdgeS005G026082P05AtanDown * q11EdgeS005G026082P05AtanDown) := pow_two q11EdgeS005G026082P05AtanDown
  have hBridge10 : (q11EdgeS005G026082P05AtanDown ^ 2) = N3.frac (14079877050725529021225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (553342862274808752253754712810585054105214911131409381475632757225220381848894846748881248246326182414541015625 : Int) * (14079877050725529021225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (7790999467725856849264858728227827669985718455681490727034903598580400616123653311130589634368462947996522915011441656524023681640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G026082P05AtanP5 * (q11EdgeS005G026082P05AtanDown ^ 2)) = N3.frac (7790999467725856849264858728227827669985718455681490727034903598580400616123653311130589634368462947996522915011441656524023681640625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7790999467725856849264858728227827669985718455681490727034903598580400616123653311130589634368462947996522915011441656524023681640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (7790999467725856849264858728227827669985718455681490727034903598580400616123653311130589634368462947996522915011441656524023681640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082P05AtanP5 * (q11EdgeS005G026082P05AtanDown ^ 2)) = q11EdgeS005G026082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P05AtanDown ^ 2) 5 q11EdgeS005G026082P05AtanP5 q11EdgeS005G026082P05AtanP6 q11EdgeS005G026082P05AtanP5_exact hBridge19
def q11EdgeS005G026082P05AtanSeries : QI := ⟨((28412569151039248405554012404378441468059644436621923502053967522475583884115578244136064007308383766146192324028713502500924916710690046166690906545762855805 : Rat) / (77 * 2 ^ 520)), ((28412569151290574452314589111129372847989597847230161679589658342199968807924896785068177769288998008343924343081181315094788956703473941470766085586124543107 : Rat) / (77 * 2 ^ 520))⟩
def q11EdgeS005G026082P05AtanShifted : QI := ⟨((94645742430476915446904618009122285965391639048348050763070538974764527151593709456534382498680418982253549034881208339875878152891326212453397871824978363608515739553289377 : Rat) / (36716461181640625 * 2 ^ 520)), ((94645742430596757044950382654062643104004747011611024460923896327393188394112613848829627275664359106862757411392750570939954551731923321455751719127582456248812723314699103 : Rat) / (36716461181640625 * 2 ^ 520))⟩
def q11EdgeS005G026082P05AtanPositive : QI := ⟨((103314710376757917570203195361880933450947670201482364922732362874936872752765178053808030396984250734903711186879498099232944725701684331596417272142630741558750693199369377 : Rat) / (36716461181640625 * 2 ^ 520)), ((103314710376877759168879087698841297899538317181384651457387423821428823967259616034461780929776090711327949056163776880548566811236836754268045441330317772361813418521733983 : Rat) / (36716461181640625 * 2 ^ 520))⟩
def q11EdgeS005G026082P05AtanValue : QI := ⟨((-901370681041 : Rat) / 1099511627776), ((-901370681039 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f2a05404d87620ab : q11EdgeS005G026082P05AtanSeries.lo = N3.frac (28412569151039248405554012404378441468059644436621923502053967522475583884115578244136064007308383766146192324028713502500924916710690046166690906545762855805) (((77 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G026082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5df4f4f73f2cde8e : q11EdgeS005G026082P05AtanSeries.hi = N3.frac (28412569151290574452314589111129372847989597847230161679589658342199968807924896785068177769288998008343924343081181315094788956703473941470766085586124543107) (((77 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G026082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P05AtanSeries_exact : atser q11EdgeS005G026082P05AtanRatio = q11EdgeS005G026082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G026082P05AtanRatio q11EdgeS005G026082P05AtanDown q11EdgeS005G026082P05AtanUp q11EdgeS005G026082P05AtanH0 q11EdgeS005G026082P05AtanP6 q11EdgeS005G026082P05AtanSeries
    q11EdgeS005G026082P05AtanDown_exact q11EdgeS005G026082P05AtanUp_exact q11EdgeS005G026082P05AtanH0_exact q11EdgeS005G026082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G026082P05AtanDown = N3.frac (118658657715) (1099511627776) := by simp only [q11EdgeS005G026082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G026082P05AtanUp = N3.frac (29664664429) (274877906944) := by simp only [q11EdgeS005G026082P05AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G026082P05AtanH0 = N3.frac (198066679727790584869226189933331242610676643047735145198623374023504602658185397355164124013283362456124810079706925234177) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_667ead547eb711a2
  have hBridge7 : q11EdgeS005G026082P05AtanP6 = N3.frac (7790999467725856849264858728227827669985718455681490727034903598580400616123653311130589634368462947996522915011441656524023681640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_884d771b0040ada8
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (118658657715 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G026082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (118658657715 : Int) * (198066679727790584869226189933331242610676643047735145198623374023504602658185397355164124013283362456124810079706925234177 : Int) * (((77 * 2 ^ 440 : Nat) : Int) : Int) = (23502326354566432383197168508212730586655902791946439000099276627453455011544700207777686078940002618985595544567325908877304862725555 : Int) * 1099511627776 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G026082P05AtanDown * q11EdgeS005G026082P05AtanH0) = N3.frac (23502326354566432383197168508212730586655902791946439000099276627453455011544700207777686078940002618985595544567325908877304862725555) (((77 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (118658657715 : Int) * (7790999467725856849264858728227827669985718455681490727034903598580400616123653311130589634368462947996522915011441656524023681640625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (924469539098629637332007221210616012030841345171068405240181122961973516616191688360771035090654445136979257582496690830176722714349051513671875 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G026082P05AtanDown * q11EdgeS005G026082P05AtanP6) = N3.frac (924469539098629637332007221210616012030841345171068405240181122961973516616191688360771035090654445136979257582496690830176722714349051513671875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (924469539098629637332007221210616012030841345171068405240181122961973516616191688360771035090654445136979257582496690830176722714349051513671875 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (71113041469125356717846709323893539386987795782389877326167778689382578201245514489290079622358034241306096737115130063859747901103773193359375 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G026082P05AtanDown * q11EdgeS005G026082P05AtanP6) / (13 : Rat)) = N3.frac (71113041469125356717846709323893539386987795782389877326167778689382578201245514489290079622358034241306096737115130063859747901103773193359375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : ((23502326354566432383197168508212730586655902791946439000099276627453455011544700207777686078940002618985595544567325908877304862725555 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (71113041469125356717846709323893539386987795782389877326167778689382578201245514489290079622358034241306096737115130063859747901103773193359375 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((77 * 2 ^ 520 : Nat) : Int) : Int) = (28412569151039248405554012404378441468059644436621923502053967522475583884115578244136064007308383766146192324028713502500924916710690046166690906545762855805 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G026082P05AtanDown * q11EdgeS005G026082P05AtanH0) - ((q11EdgeS005G026082P05AtanDown * q11EdgeS005G026082P05AtanP6) / (13 : Rat))) = N3.frac (28412569151039248405554012404378441468059644436621923502053967522475583884115578244136064007308383766146192324028713502500924916710690046166690906545762855805) (((77 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt37 : ((23502326354566432383197168508212730586655902791946439000099276627453455011544700207777686078940002618985595544567325908877304862725555 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (71113041469125356717846709323893539386987795782389877326167778689382578201245514489290079622358034241306096737115130063859747901103773193359375 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((77 * 2 ^ 520 : Nat) : Int) : Int) = (28412569151050199813940257709312989861295524041687519622604455563583813722033743161179055816539734438408035461301874641398440646740524447343460887617540199555 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G026082P05AtanDown * q11EdgeS005G026082P05AtanH0) + ((q11EdgeS005G026082P05AtanDown * q11EdgeS005G026082P05AtanP6) / (13 : Rat))) = N3.frac (28412569151050199813940257709312989861295524041687519622604455563583813722033743161179055816539734438408035461301874641398440646740524447343460887617540199555) (((77 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((29664664429 : Int) * 1099511627776 - (118658657715 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G026082P05AtanUp - q11EdgeS005G026082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt47 : ((28412569151050199813940257709312989861295524041687519622604455563583813722033743161179055816539734438408035461301874641398440646740524447343460887617540199555 : Int) * 1099511627776 + (1 : Int) * ((77 * 2 ^ 520 : Nat) : Int)) * (((77 * 2 ^ 520 : Nat) : Int) : Int) = (28412569151290574452314589111129372847989597847230161679589658342199968807924896785068177769288998008343924343081181315094788956703473941470766085586124543107 : Int) * ((77 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G026082P05AtanDown * q11EdgeS005G026082P05AtanH0) + ((q11EdgeS005G026082P05AtanDown * q11EdgeS005G026082P05AtanP6) / (13 : Rat))) + (q11EdgeS005G026082P05AtanUp - q11EdgeS005G026082P05AtanDown)) = N3.frac (28412569151290574452314589111129372847989597847230161679589658342199968807924896785068177769288998008343924343081181315094788956703473941470766085586124543107) (((77 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G026082P05AtanSeries.lo = N3.frac (28412569151039248405554012404378441468059644436621923502053967522475583884115578244136064007308383766146192324028713502500924916710690046166690906545762855805) (((77 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f2a05404d87620ab
  have hBridge52 : q11EdgeS005G026082P05AtanSeries.hi = N3.frac (28412569151290574452314589111129372847989597847230161679589658342199968807924896785068177769288998008343924343081181315094788956703473941470766085586124543107) (((77 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5df4f4f73f2cde8e
  have hInt53 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt54 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt55 : (28412569151039248405554012404378441468059644436621923502053967522475583884115578244136064007308383766146192324028713502500924916710690046166690906545762855805 : Int) * ((77 * 2 ^ 520 : Nat) : Int) = (28412569151039248405554012404378441468059644436621923502053967522475583884115578244136064007308383766146192324028713502500924916710690046166690906545762855805 : Int) * ((77 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G026082P05AtanDown * q11EdgeS005G026082P05AtanH0) - ((q11EdgeS005G026082P05AtanDown * q11EdgeS005G026082P05AtanP6) / (13 : Rat))) = q11EdgeS005G026082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt58 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt59 : (28412569151290574452314589111129372847989597847230161679589658342199968807924896785068177769288998008343924343081181315094788956703473941470766085586124543107 : Int) * ((77 * 2 ^ 520 : Nat) : Int) = (28412569151290574452314589111129372847989597847230161679589658342199968807924896785068177769288998008343924343081181315094788956703473941470766085586124543107 : Int) * ((77 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G026082P05AtanDown * q11EdgeS005G026082P05AtanH0) + ((q11EdgeS005G026082P05AtanDown * q11EdgeS005G026082P05AtanP6) / (13 : Rat))) + (q11EdgeS005G026082P05AtanUp - q11EdgeS005G026082P05AtanDown)) = q11EdgeS005G026082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_efbf531ee801dc3c : q11EdgeS005G026082P05AtanShifted.lo = N3.frac (94645742430476915446904618009122285965391639048348050763070538974764527151593709456534382498680418982253549034881208339875878152891326212453397871824978363608515739553289377) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G026082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1080985a64990b10 : q11EdgeS005G026082P05AtanShifted.hi = N3.frac (94645742430596757044950382654062643104004747011611024460923896327393188394112613848829627275664359106862757411392750570939954551731923321455751719127582456248812723314699103) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G026082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P05AtanShifted_exact : atanS q11EdgeS005G026082P05AtanReduced = q11EdgeS005G026082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G026082P05AtanReduced q11EdgeS005G026082P05AtanRatio q11EdgeS005G026082P05AtanIndex q11EdgeS005G026082P05AtanSeries q11EdgeS005G026082P05AtanShifted
    q11EdgeS005G026082P05AtanIndex_exact q11EdgeS005G026082P05AtanRatio_exact q11EdgeS005G026082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G026082P05AtanSeries.lo = N3.frac (28412569151039248405554012404378441468059644436621923502053967522475583884115578244136064007308383766146192324028713502500924916710690046166690906545762855805) (((77 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f2a05404d87620ab
  have hBridge9 : q11EdgeS005G026082P05AtanSeries.hi = N3.frac (28412569151290574452314589111129372847989597847230161679589658342199968807924896785068177769288998008343924343081181315094788956703473941470766085586124543107) (((77 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5df4f4f73f2cde8e
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt12 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt13 : ((643501108793284386802 : Int) * ((77 * 2 ^ 520 : Nat) : Int) + (28412569151039248405554012404378441468059644436621923502053967522475583884115578244136064007308383766146192324028713502500924916710690046166690906545762855805 : Int) * 1000000000000000000000) * (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) = (94645742430476915446904618009122285965391639048348050763070538974764527151593709456534382498680418982253549034881208339875878152891326212453397871824978363608515739553289377 : Int) * 1000000000000000000000 * ((77 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G026082P05AtanSeries.lo) = N3.frac (94645742430476915446904618009122285965391639048348050763070538974764527151593709456534382498680418982253549034881208339875878152891326212453397871824978363608515739553289377) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt17 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt18 : ((643501108793284386803 : Int) * ((77 * 2 ^ 520 : Nat) : Int) + (28412569151290574452314589111129372847989597847230161679589658342199968807924896785068177769288998008343924343081181315094788956703473941470766085586124543107 : Int) * 1000000000000000000000) * (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) = (94645742430596757044950382654062643104004747011611024460923896327393188394112613848829627275664359106862757411392750570939954551731923321455751719127582456248812723314699103 : Int) * 1000000000000000000000 * ((77 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G026082P05AtanSeries.hi) = N3.frac (94645742430596757044950382654062643104004747011611024460923896327393188394112613848829627275664359106862757411392750570939954551731923321455751719127582456248812723314699103) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G026082P05AtanShifted.lo = N3.frac (94645742430476915446904618009122285965391639048348050763070538974764527151593709456534382498680418982253549034881208339875878152891326212453397871824978363608515739553289377) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_efbf531ee801dc3c
  have hBridge21 : q11EdgeS005G026082P05AtanShifted.hi = N3.frac (94645742430596757044950382654062643104004747011611024460923896327393188394112613848829627275664359106862757411392750570939954551731923321455751719127582456248812723314699103) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1080985a64990b10
  have hInt22 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt23 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt24 : (94645742430476915446904618009122285965391639048348050763070538974764527151593709456534382498680418982253549034881208339875878152891326212453397871824978363608515739553289377 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) = (94645742430476915446904618009122285965391639048348050763070538974764527151593709456534382498680418982253549034881208339875878152891326212453397871824978363608515739553289377 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G026082P05AtanSeries.lo) = q11EdgeS005G026082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt27 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt28 : (94645742430596757044950382654062643104004747011611024460923896327393188394112613848829627275664359106862757411392750570939954551731923321455751719127582456248812723314699103 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) = (94645742430596757044950382654062643104004747011611024460923896327393188394112613848829627275664359106862757411392750570939954551731923321455751719127582456248812723314699103 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G026082P05AtanSeries.hi) = q11EdgeS005G026082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G026082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_204a2e79f23d119c : q11EdgeS005G026082P05AtanPositive.lo = N3.frac (103314710376757917570203195361880933450947670201482364922732362874936872752765178053808030396984250734903711186879498099232944725701684331596417272142630741558750693199369377) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G026082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_067ce2e21f66dd3e : q11EdgeS005G026082P05AtanPositive.hi = N3.frac (103314710376877759168879087698841297899538317181384651457387423821428823967259616034461780929776090711327949056163776880548566811236836754268045441330317772361813418521733983) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G026082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P05AtanPositive_exact : atanP q11EdgeS005G026082P05AtanMagnitude = q11EdgeS005G026082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G026082P05AtanMagnitude q11EdgeS005G026082P05AtanReduced q11EdgeS005G026082P05AtanShifted q11EdgeS005G026082P05AtanPositive
    q11EdgeS005G026082P05AtanReduced_exact q11EdgeS005G026082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G026082P05AtanMagnitude = N3.frac (4456830270945813652643) (4160337121862500000000) := by simp only [q11EdgeS005G026082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (4160337121862500000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 4160337121862500000000 < (4456830270945813652643 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G026082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G026082P05AtanShifted.lo = N3.frac (94645742430476915446904618009122285965391639048348050763070538974764527151593709456534382498680418982253549034881208339875878152891326212453397871824978363608515739553289377) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_efbf531ee801dc3c
  have hBridge24 : q11EdgeS005G026082P05AtanShifted.hi = N3.frac (94645742430596757044950382654062643104004747011611024460923896327393188394112613848829627275664359106862757411392750570939954551731923321455751719127582456248812723314699103) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1080985a64990b10
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt32 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt33 : ((157079632679489661923 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) - (94645742430596757044950382654062643104004747011611024460923896327393188394112613848829627275664359106862757411392750570939954551731923321455751719127582456248812723314699103 : Int) * 100000000000000000000) * (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) = (103314710376757917570203195361880933450947670201482364922732362874936872752765178053808030396984250734903711186879498099232944725701684331596417272142630741558750693199369377 : Int) * 100000000000000000000 * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G026082P05AtanShifted.hi) = N3.frac (103314710376757917570203195361880933450947670201482364922732362874936872752765178053808030396984250734903711186879498099232944725701684331596417272142630741558750693199369377) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt42 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt43 : ((314159265358979323847 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) - (94645742430476915446904618009122285965391639048348050763070538974764527151593709456534382498680418982253549034881208339875878152891326212453397871824978363608515739553289377 : Int) * 200000000000000000000) * (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) = (103314710376877759168879087698841297899538317181384651457387423821428823967259616034461780929776090711327949056163776880548566811236836754268045441330317772361813418521733983 : Int) * 200000000000000000000 * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G026082P05AtanShifted.lo) = N3.frac (103314710376877759168879087698841297899538317181384651457387423821428823967259616034461780929776090711327949056163776880548566811236836754268045441330317772361813418521733983) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G026082P05AtanPositive.lo = N3.frac (103314710376757917570203195361880933450947670201482364922732362874936872752765178053808030396984250734903711186879498099232944725701684331596417272142630741558750693199369377) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_204a2e79f23d119c
  have hBridge46 : q11EdgeS005G026082P05AtanPositive.hi = N3.frac (103314710376877759168879087698841297899538317181384651457387423821428823967259616034461780929776090711327949056163776880548566811236836754268045441330317772361813418521733983) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_067ce2e21f66dd3e
  have hInt47 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt48 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt49 : (103314710376757917570203195361880933450947670201482364922732362874936872752765178053808030396984250734903711186879498099232944725701684331596417272142630741558750693199369377 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) = (103314710376757917570203195361880933450947670201482364922732362874936872752765178053808030396984250734903711186879498099232944725701684331596417272142630741558750693199369377 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G026082P05AtanShifted.hi) = q11EdgeS005G026082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt52 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt53 : (103314710376877759168879087698841297899538317181384651457387423821428823967259616034461780929776090711327949056163776880548566811236836754268045441330317772361813418521733983 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) = (103314710376877759168879087698841297899538317181384651457387423821428823967259616034461780929776090711327949056163776880548566811236836754268045441330317772361813418521733983 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G026082P05AtanShifted.lo) = q11EdgeS005G026082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G026082P05AtanValue_exact : atanI q11EdgeS005G026082P05AtanArgument = q11EdgeS005G026082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G026082P05AtanArgument q11EdgeS005G026082P05AtanMagnitude q11EdgeS005G026082P05AtanPositive q11EdgeS005G026082P05AtanValue
    q11EdgeS005G026082P05AtanMagnitude_exact q11EdgeS005G026082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G026082P05AtanArgument = N3.frac (-4456830270945813652643) (4160337121862500000000) := by simp only [q11EdgeS005G026082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (4160337121862500000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-4456830270945813652643 : Int) * 1 < (0 : Int) * 4160337121862500000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G026082P05AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G026082P05AtanPositive.lo = N3.frac (103314710376757917570203195361880933450947670201482364922732362874936872752765178053808030396984250734903711186879498099232944725701684331596417272142630741558750693199369377) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_204a2e79f23d119c
  have hBridge10 : q11EdgeS005G026082P05AtanPositive.hi = N3.frac (103314710376877759168879087698841297899538317181384651457387423821428823967259616034461780929776090711327949056163776880548566811236836754268045441330317772361813418521733983) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_067ce2e21f66dd3e
  have hBridge11 : (-q11EdgeS005G026082P05AtanPositive.hi) = N3.frac (-103314710376877759168879087698841297899538317181384651457387423821428823967259616034461780929776090711327949056163776880548566811236836754268045441330317772361813418521733983) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (103314710376877759168879087698841297899538317181384651457387423821428823967259616034461780929776090711327949056163776880548566811236836754268045441330317772361813418521733983) (((36716461181640625 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((36716461181640625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt13 : (-901370681041 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) ≤ (-103314710376877759168879087698841297899538317181384651457387423821428823967259616034461780929776090711327949056163776880548566811236836754268045441330317772361813418521733983 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 86634582104992971186515029827146490926163688196045879444971885170043563647399909854442102283704106453229881763804224315227674569845997169225719185606320177969120717614088192 rfl
  have hInt14 : (-103314710376877759168879087698841297899538317181384651457387423821428823967259616034461780929776090711327949056163776880548566811236836754268045441330317772361813418521733983 : Int) * 1099511627776 < ((-901370681041 : Int)+1) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 39390956299008490808992773500716076434177030576612114950134832501657587514180060508563796270843203597079255575106838418627189807170590463327429126584655822030879282385911807 rfl
  have hBridge15 : (rdn (-q11EdgeS005G026082P05AtanPositive.hi)) = N3.frac (-901370681041) 1099511627776 := root129_rdn_cert (-901370681041 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G026082P05AtanPositive.lo) = N3.frac (-103314710376757917570203195361880933450947670201482364922732362874936872752765178053808030396984250734903711186879498099232944725701684331596417272142630741558750693199369377) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (103314710376757917570203195361880933450947670201482364922732362874936872752765178053808030396984250734903711186879498099232944725701684331596417272142630741558750693199369377) (((36716461181640625 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((36716461181640625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt18 : ((-901370681039 : Int)-1) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) < (-103314710376757917570203195361880933450947670201482364922732362874936872752765178053808030396984250734903711186879498099232944725701684331596417272142630741558750693199369377 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 92376274936400018851622229363386853527164394566340181003717684229502041492703584440819441977480039999900019355410335666184154512781264572441065768135093783393002998042984447 rfl
  have hInt19 : (-103314710376757917570203195361880933450947670201482364922732362874936872752765178053808030396984250734903711186879498099232944725701684331596417272142630741558750693199369377 : Int) * 1099511627776 ≤ (-901370681039 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 33649263467601443143885573964475713833176324206317813391389033442199109668876385922186456577067270050409117983500727067670709864235323060112082544055882216606997001957015552 rfl
  have hBridge20 : (rup (-q11EdgeS005G026082P05AtanPositive.lo)) = N3.frac (-901370681039) 1099511627776 := root129_rup_cert (-901370681039 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G026082P05AtanValue.lo = N3.frac (-901370681041) (1099511627776) := by simp only [q11EdgeS005G026082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G026082P05AtanValue.hi = N3.frac (-901370681039) (1099511627776) := by simp only [q11EdgeS005G026082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-901370681041 : Int) * 1099511627776 = (-901370681041 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G026082P05AtanPositive.hi)) = q11EdgeS005G026082P05AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-901370681039 : Int) * 1099511627776 = (-901370681039 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G026082P05AtanPositive.lo)) = q11EdgeS005G026082P05AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G026082P05 : EV := ⟨⟨((168369670959 : Rat) / 1099511627776), ((84184835481 : Rat) / 549755813888)⟩, ⟨((8748381491 : Rat) / 274877906944), ((34993525965 : Rat) / 1099511627776)⟩, ⟨((-901370681041 : Rat) / 1099511627776), ((-901370681039 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G026082P05AtU_exact : edge q11EdgeS005G026082P05U q11EdgeS005G026082Y = q11EdgeS005G026082P05 := by
  refine q11Edge082_exact q11EdgeS005G026082P05U q11EdgeS005G026082Y q11EdgeS005G026082P05LogArgument q11EdgeS005G026082P05AtanArgument q11EdgeS005G026082P05LogValue q11EdgeS005G026082P05AtanValue q11EdgeS005G026082P05
    q11EdgeS005G026082P05LogArgument_exact q11EdgeS005G026082P05AtanArgument_exact q11EdgeS005G026082P05LogValue_exact q11EdgeS005G026082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G026082P05U = N3.frac (-4456830270945813652643) (5905877166353700402500) := by simp only [q11EdgeS005G026082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G026082Y = N3.frac (1664134848745000000) (2362350866541480161) := by simp only [q11EdgeS005G026082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (5905877166353700402500 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-4456830270945813652643 : Int) * 1 < (0 : Int) * 5905877166353700402500 := by decide +kernel
  have hBridge19 : q11EdgeS005G026082P05U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (2362350866541480161 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 2362350866541480161 ≤ (1664134848745000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G026082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G026082P05LogValue.lo = N3.frac (8748381491) (137438953472) := by simp only [q11EdgeS005G026082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G026082P05LogValue.hi = N3.frac (34993525965) (549755813888) := by simp only [q11EdgeS005G026082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (8748381491 : Int) * (274877906944 : Int) = (8748381491 : Int) * 2 * 137438953472 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P05LogValue.lo) = N3.frac (8748381491) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (34993525965 : Int) * (1099511627776 : Int) = (34993525965 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P05LogValue.hi) = N3.frac (34993525965) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G026082P05AtanValue.lo = N3.frac (-901370681041) (1099511627776) := by simp only [q11EdgeS005G026082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G026082P05AtanValue.hi = N3.frac (-901370681039) (1099511627776) := by simp only [q11EdgeS005G026082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((34993525965 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1064518101811 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1064518101811) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5905877166353700402500 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (6493580616622667468113801379840000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-4456830270945813652643 : Int) * (-1064518101811 : Int) * (6493580616622667468113801379840000 : Int) = (4744376500121042373148454863236473 : Int) * 5905877166353700402500 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G026082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P05LogValue.hi) - (1 : Rat))) = N3.frac (4744376500121042373148454863236473) (6493580616622667468113801379840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (40584878853891671675711258624 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (1664134848745000000 : Int) * (-901370681041 : Int) * (40584878853891671675711258624 : Int) = (-23437536905583471470992890625 : Int) * 2362350866541480161 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G026082Y * q11EdgeS005G026082P05AtanValue.lo) = N3.frac (-23437536905583471470992890625) (40584878853891671675711258624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (6493580616622667468113801379840000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (40584878853891671675711258624 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (6493580616622667468113801379840000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((4744376500121042373148454863236473 : Int) * 40584878853891671675711258624 + (-23437536905583471470992890625 : Int) * 6493580616622667468113801379840000) * (6493580616622667468113801379840000 : Int) = (994370595227686937789592363236473 : Int) * 6493580616622667468113801379840000 * 40584878853891671675711258624 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G026082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G026082Y * q11EdgeS005G026082P05AtanValue.lo)) = N3.frac (994370595227686937789592363236473) (6493580616622667468113801379840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((8748381491 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-266129525453 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P05LogValue.lo) - (1 : Rat)) = N3.frac (-266129525453) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5905877166353700402500 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (1623395154155666867028450344960000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-4456830270945813652643 : Int) * (-266129525453 : Int) * (1623395154155666867028450344960000 : Int) = (1186094125031374800854850169222279 : Int) * 5905877166353700402500 * 274877906944 := by decide +kernel
  have hBridge67 : (q11EdgeS005G026082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P05LogValue.lo) - (1 : Rat))) = N3.frac (1186094125031374800854850169222279) (1623395154155666867028450344960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (40584878853891671675711258624 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (1664134848745000000 : Int) * (-901370681039 : Int) * (40584878853891671675711258624 : Int) = (-23437536905531467256969609375 : Int) * 2362350866541480161 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G026082Y * q11EdgeS005G026082P05AtanValue.hi) = N3.frac (-23437536905531467256969609375) (40584878853891671675711258624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1623395154155666867028450344960000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (40584878853891671675711258624 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1623395154155666867028450344960000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((1186094125031374800854850169222279 : Int) * 40584878853891671675711258624 + (-23437536905531467256969609375 : Int) * 1623395154155666867028450344960000) * (1623395154155666867028450344960000 : Int) = (248592648810116110576065794222279 : Int) * 1623395154155666867028450344960000 * 40584878853891671675711258624 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G026082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G026082Y * q11EdgeS005G026082P05AtanValue.hi)) = N3.frac (248592648810116110576065794222279) (1623395154155666867028450344960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (6493580616622667468113801379840000 : Nat) := by decide +kernel
  have hInt79 : (168369670959 : Int) * 6493580616622667468113801379840000 ≤ (994370595227686937789592363236473 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (994370595227686937789592363236473 : Int) * 1099511627776 < ((168369670959 : Int)+1) * 6493580616622667468113801379840000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G026082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G026082Y * q11EdgeS005G026082P05AtanValue.lo))) = N3.frac (168369670959) 1099511627776 := root129_rdn_cert (168369670959 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1623395154155666867028450344960000 : Nat) := by decide +kernel
  have hInt83 : ((168369670962 : Int)-1) * 1623395154155666867028450344960000 < (248592648810116110576065794222279 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (248592648810116110576065794222279 : Int) * 1099511627776 ≤ (168369670962 : Int) * 1623395154155666867028450344960000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G026082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G026082Y * q11EdgeS005G026082P05AtanValue.hi))) = N3.frac (168369670962) 1099511627776 := root129_rup_cert (168369670962 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G026082P05.g.lo = N3.frac (168369670959) (1099511627776) := by simp only [q11EdgeS005G026082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (168369670959 : Int) * 1099511627776 = (168369670959 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G026082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G026082Y * q11EdgeS005G026082P05AtanValue.lo))) = q11EdgeS005G026082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G026082P05.g.hi = N3.frac (84184835481) (549755813888) := by simp only [q11EdgeS005G026082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (168369670962 : Int) * 549755813888 = (84184835481 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G026082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G026082Y * q11EdgeS005G026082P05AtanValue.hi))) = q11EdgeS005G026082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G026082P05.l.lo = N3.frac (8748381491) (274877906944) := by simp only [q11EdgeS005G026082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (8748381491 : Int) * 274877906944 = (8748381491 : Int) * 274877906944 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P05LogValue.lo) = q11EdgeS005G026082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G026082P05.l.hi = N3.frac (34993525965) (1099511627776) := by simp only [q11EdgeS005G026082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (34993525965 : Int) * 1099511627776 = (34993525965 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P05LogValue.hi) = q11EdgeS005G026082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G026082P05.a.lo = N3.frac (-901370681041) (1099511627776) := by simp only [q11EdgeS005G026082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-901370681041 : Int) * 1099511627776 = (-901370681041 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G026082P05AtanValue.lo = q11EdgeS005G026082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G026082P05.a.hi = N3.frac (-901370681039) (1099511627776) := by simp only [q11EdgeS005G026082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-901370681039 : Int) * 1099511627776 = (-901370681039 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G026082P05AtanValue.hi = q11EdgeS005G026082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G026082P05_exact : edge (q11EdgeS005G026082X - pinnedEdge 5) q11EdgeS005G026082Y = q11EdgeS005G026082P05 := by
  rw [q11EdgeS005G026082P05U_exact]
  exact q11EdgeS005G026082P05AtU_exact

end Li2Lean.P0.Q11Data
end
