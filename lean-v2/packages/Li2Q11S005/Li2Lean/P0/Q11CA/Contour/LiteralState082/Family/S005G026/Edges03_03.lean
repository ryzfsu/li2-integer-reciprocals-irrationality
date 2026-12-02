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

def q11EdgeS005G026082P03U : Rat := ((-1490180489678694276009 : Rat) / 2952938583176850201250)
def q11EdgeS005G026082P03LogArgument : Rat := ((6547739133705820601537037659589380672968081 : Rat) / 8719846276014503454396155651182165501562500)
def q11EdgeS005G026082P03AtanArgument : Rat := ((-1490180489678694276009 : Rat) / 2080168560931250000000)
theorem q11EdgeS005G026082P03U_exact : q11EdgeS005G026082X - pinnedEdge 3 = q11EdgeS005G026082P03U := by
  have hBridge1 : q11EdgeS005G026082X = N3.frac (1421624499227348399089) (11811754332707400805000) := by simp only [q11EdgeS005G026082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2952938583176850201250 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1421624499227348399089 : Int) * 32 - (20 : Int) * 11811754332707400805000) * (2952938583176850201250 : Int) = (-1490180489678694276009 : Int) * 11811754332707400805000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G026082X - pinnedEdge 3) = N3.frac (-1490180489678694276009) (2952938583176850201250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G026082P03U = N3.frac (-1490180489678694276009) (2952938583176850201250) := by simp only [q11EdgeS005G026082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (2952938583176850201250 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2952938583176850201250 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-1490180489678694276009 : Int) * 2952938583176850201250 = (-1490180489678694276009 : Int) * 2952938583176850201250 := by decide +kernel
  have hBridge12 : (q11EdgeS005G026082X - pinnedEdge 3) = q11EdgeS005G026082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G026082P03LogArgument_exact : q11EdgeS005G026082P03U ^ 2 + q11EdgeS005G026082Y ^ 2 = q11EdgeS005G026082P03LogArgument := by
  have hBridge1 : q11EdgeS005G026082P03U = N3.frac (-1490180489678694276009) (2952938583176850201250) := by simp only [q11EdgeS005G026082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2952938583176850201250 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2952938583176850201250 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (8719846276014503454396155651182165501562500 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-1490180489678694276009 : Int) * (-1490180489678694276009 : Int) * (8719846276014503454396155651182165501562500 : Int) = (2220637891819033057669811097089380672968081 : Int) * 2952938583176850201250 * 2952938583176850201250 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082P03U * q11EdgeS005G026082P03U) = N3.frac (2220637891819033057669811097089380672968081) (8719846276014503454396155651182165501562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P03U ^ 2) = (q11EdgeS005G026082P03U * q11EdgeS005G026082P03U) := pow_two q11EdgeS005G026082P03U
  have hBridge8 : (q11EdgeS005G026082P03U ^ 2) = N3.frac (2220637891819033057669811097089380672968081) (8719846276014503454396155651182165501562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082Y = N3.frac (1664134848745000000) (2362350866541480161) := by simp only [q11EdgeS005G026082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5580701616649282210813539616756585921 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1664134848745000000 : Int) * (1664134848745000000 : Int) * (5580701616649282210813539616756585921 : Int) = (2769344794807544028075025000000000000 : Int) * 2362350866541480161 * 2362350866541480161 := by decide +kernel
  have hBridge14 : (q11EdgeS005G026082Y * q11EdgeS005G026082Y) = N3.frac (2769344794807544028075025000000000000) (5580701616649282210813539616756585921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G026082Y ^ 2) = (q11EdgeS005G026082Y * q11EdgeS005G026082Y) := pow_two q11EdgeS005G026082Y
  have hBridge16 : (q11EdgeS005G026082Y ^ 2) = N3.frac (2769344794807544028075025000000000000) (5580701616649282210813539616756585921) := hBridge15.trans hBridge14
  have hInt17 : (8719846276014503454396155651182165501562500 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5580701616649282210813539616756585921 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8719846276014503454396155651182165501562500 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((2220637891819033057669811097089380672968081 : Int) * 5580701616649282210813539616756585921 + (2769344794807544028075025000000000000 : Int) * 8719846276014503454396155651182165501562500) * (8719846276014503454396155651182165501562500 : Int) = (6547739133705820601537037659589380672968081 : Int) * 8719846276014503454396155651182165501562500 * 5580701616649282210813539616756585921 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G026082P03U ^ 2) + (q11EdgeS005G026082Y ^ 2)) = N3.frac (6547739133705820601537037659589380672968081) (8719846276014503454396155651182165501562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G026082P03LogArgument = N3.frac (6547739133705820601537037659589380672968081) (8719846276014503454396155651182165501562500) := by simp only [q11EdgeS005G026082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (8719846276014503454396155651182165501562500 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (8719846276014503454396155651182165501562500 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (6547739133705820601537037659589380672968081 : Int) * 8719846276014503454396155651182165501562500 = (6547739133705820601537037659589380672968081 : Int) * 8719846276014503454396155651182165501562500 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G026082P03U ^ 2) + (q11EdgeS005G026082Y ^ 2)) = q11EdgeS005G026082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G026082P03AtanArgument_exact : q11EdgeS005G026082P03U / q11EdgeS005G026082Y = q11EdgeS005G026082P03AtanArgument := by
  have hBridge1 : q11EdgeS005G026082P03U = N3.frac (-1490180489678694276009) (2952938583176850201250) := by simp only [q11EdgeS005G026082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082Y = N3.frac (1664134848745000000) (2362350866541480161) := by simp only [q11EdgeS005G026082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (2952938583176850201250 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2080168560931250000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1664134848745000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-1490180489678694276009 : Int) * 2362350866541480161 * (2080168560931250000000 : Int) = (-1490180489678694276009 : Int) * 2952938583176850201250 * (1664134848745000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082P03U / q11EdgeS005G026082Y) = N3.frac (-1490180489678694276009) (2080168560931250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G026082P03AtanArgument = N3.frac (-1490180489678694276009) (2080168560931250000000) := by simp only [q11EdgeS005G026082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (2080168560931250000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2080168560931250000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-1490180489678694276009 : Int) * 2080168560931250000000 = (-1490180489678694276009 : Int) * 2080168560931250000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G026082P03U / q11EdgeS005G026082Y) = q11EdgeS005G026082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G026082P03LogK : Int := 0
def q11EdgeS005G026082P03LogDown : Rat := ((825624109103 : Rat) / 1099511627776)
def q11EdgeS005G026082P03LogUp : Rat := ((51601506819 : Rat) / 68719476736)
def q11EdgeS005G026082P03LogY : Rat := ((-273887518673 : Rat) / 1925135736879)
theorem q11EdgeS005G026082P03LogK_exact : logRed q11EdgeS005G026082P03LogArgument = q11EdgeS005G026082P03LogK := by
  have hBridge1 : q11EdgeS005G026082P03LogArgument = N3.frac (6547739133705820601537037659589380672968081) (8719846276014503454396155651182165501562500) := by simp only [q11EdgeS005G026082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (8719846276014503454396155651182165501562500 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (1282853174801867327178511735880523011653821 : Int) * 6547739133705820601537037659589380672968081 + (-963295414800380055237183075251701177728035 : Int) * 8719846276014503454396155651182165501562500 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G026082P03LogArgument.num = (6547739133705820601537037659589380672968081 : Int) ∧ q11EdgeS005G026082P03LogArgument.den = (8719846276014503454396155651182165501562500 : Nat) := N3.canonical hInt2 (1282853174801867327178511735880523011653821) (-963295414800380055237183075251701177728035) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 6547739133705820601537037659589380672968081 := by decide +kernel
  have hInt6 : (6547739133705820601537037659589380672968081 : Nat) < 2 ^ (142 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 6547739133705820601537037659589380672968081 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 8719846276014503454396155651182165501562500 := by decide +kernel
  have hInt9 : (8719846276014503454396155651182165501562500 : Nat) < 2 ^ (142 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 8719846276014503454396155651182165501562500 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (8719846276014503454396155651182165501562500 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8719846276014503454396155651182165501562500 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (6547739133705820601537037659589380672968081 : Int) * 1 * (8719846276014503454396155651182165501562500 : Int) = (6547739133705820601537037659589380672968081 : Int) * 8719846276014503454396155651182165501562500 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G026082P03LogArgument / pow2z (0 : Int)) = N3.frac (6547739133705820601537037659589380672968081) (8719846276014503454396155651182165501562500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (8719846276014503454396155651182165501562500 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (6547739133705820601537037659589380672968081 : Int) * 3 ≤ (4 : Int) * 8719846276014503454396155651182165501562500 := by decide +kernel
  have hBridge42 : (q11EdgeS005G026082P03LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (8719846276014503454396155651182165501562500 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 8719846276014503454396155651182165501562500 ≤ (6547739133705820601537037659589380672968081 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G026082P03LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 142 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G026082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G026082P03LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 6547739133705820601537037659589380672968081 : Int) - (Nat.log2 8719846276014503454396155651182165501562500 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G026082P03LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G026082P03LogDown_exact : rdn (q11EdgeS005G026082P03LogArgument / pow2z q11EdgeS005G026082P03LogK) = q11EdgeS005G026082P03LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G026082P03LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G026082P03LogK]
  have hBridge8 : pow2z q11EdgeS005G026082P03LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082P03LogArgument = N3.frac (6547739133705820601537037659589380672968081) (8719846276014503454396155651182165501562500) := by simp only [q11EdgeS005G026082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (8719846276014503454396155651182165501562500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (8719846276014503454396155651182165501562500 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6547739133705820601537037659589380672968081 : Int) * 1 * (8719846276014503454396155651182165501562500 : Int) = (6547739133705820601537037659589380672968081 : Int) * 8719846276014503454396155651182165501562500 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082P03LogArgument / pow2z q11EdgeS005G026082P03LogK) = N3.frac (6547739133705820601537037659589380672968081) (8719846276014503454396155651182165501562500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (8719846276014503454396155651182165501562500 : Nat) := by decide +kernel
  have hInt17 : (825624109103 : Int) * 8719846276014503454396155651182165501562500 ≤ (6547739133705820601537037659589380672968081 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (6547739133705820601537037659589380672968081 : Int) * 1099511627776 < ((825624109103 : Int)+1) * 8719846276014503454396155651182165501562500 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G026082P03LogArgument / pow2z q11EdgeS005G026082P03LogK)) = N3.frac (825624109103) 1099511627776 := root129_rdn_cert (825624109103 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G026082P03LogDown = N3.frac (825624109103) (1099511627776) := by simp only [q11EdgeS005G026082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (825624109103 : Int) * 1099511627776 = (825624109103 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G026082P03LogArgument / pow2z q11EdgeS005G026082P03LogK)) = q11EdgeS005G026082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G026082P03LogUp_exact : rup (q11EdgeS005G026082P03LogArgument / pow2z q11EdgeS005G026082P03LogK) = q11EdgeS005G026082P03LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G026082P03LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G026082P03LogK]
  have hBridge8 : pow2z q11EdgeS005G026082P03LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082P03LogArgument = N3.frac (6547739133705820601537037659589380672968081) (8719846276014503454396155651182165501562500) := by simp only [q11EdgeS005G026082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (8719846276014503454396155651182165501562500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (8719846276014503454396155651182165501562500 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6547739133705820601537037659589380672968081 : Int) * 1 * (8719846276014503454396155651182165501562500 : Int) = (6547739133705820601537037659589380672968081 : Int) * 8719846276014503454396155651182165501562500 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082P03LogArgument / pow2z q11EdgeS005G026082P03LogK) = N3.frac (6547739133705820601537037659589380672968081) (8719846276014503454396155651182165501562500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (8719846276014503454396155651182165501562500 : Nat) := by decide +kernel
  have hInt17 : ((825624109104 : Int)-1) * 8719846276014503454396155651182165501562500 < (6547739133705820601537037659589380672968081 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (6547739133705820601537037659589380672968081 : Int) * 1099511627776 ≤ (825624109104 : Int) * 8719846276014503454396155651182165501562500 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G026082P03LogArgument / pow2z q11EdgeS005G026082P03LogK)) = N3.frac (825624109104) 1099511627776 := root129_rup_cert (825624109104 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G026082P03LogUp = N3.frac (51601506819) (68719476736) := by simp only [q11EdgeS005G026082P03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (825624109104 : Int) * 68719476736 = (51601506819 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G026082P03LogArgument / pow2z q11EdgeS005G026082P03LogK)) = q11EdgeS005G026082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G026082P03LogY_exact : logCoordinate q11EdgeS005G026082P03LogDown = q11EdgeS005G026082P03LogY := by
  have hBridge1 : q11EdgeS005G026082P03LogDown = N3.frac (825624109103) (1099511627776) := by simp only [q11EdgeS005G026082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((825624109103 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-273887518673 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G026082P03LogDown - (1 : Rat)) = N3.frac (-273887518673) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((825624109103 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1925135736879 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G026082P03LogDown + (1 : Rat)) = N3.frac (1925135736879) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1925135736879 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1925135736879 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-273887518673 : Int) * 1099511627776 * (1925135736879 : Int) = (-273887518673 : Int) * 1099511627776 * (1925135736879 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G026082P03LogDown - (1 : Rat)) / (q11EdgeS005G026082P03LogDown + (1 : Rat))) = N3.frac (-273887518673) (1925135736879) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G026082P03LogDown = ((q11EdgeS005G026082P03LogDown - (1 : Rat)) / (q11EdgeS005G026082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G026082P03LogDown = N3.frac (-273887518673) (1925135736879) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G026082P03LogY = N3.frac (-273887518673) (1925135736879) := by simp only [q11EdgeS005G026082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1925135736879 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1925135736879 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-273887518673 : Int) * 1925135736879 = (-273887518673 : Int) * 1925135736879 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G026082P03LogDown = q11EdgeS005G026082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G026082P03LogH0 : Rat := ((90346050984637950489132561482956858915430509882243553700917939827969328542215386752572106670138923369636416476701913603606404 : Rat) / 89733175108274004847066475503014928480372780679906671858852795234701102046255682149049546346111295663169391675820147005030795)
def q11EdgeS005G026082P03LogH1 : Rat := ((8170112643675768991401510250356351978383694119072767668799061852112553851846433038514085287426360921 : Rat) / 24211980919842444073498669812405370035659643275750926589822940538316223041716809355650806829384973995)
def q11EdgeS005G026082P03LogH2 : Rat := ((1325777090935364117140110622361282921944401343111447339239370258591896799264 : Rat) / 6532924075799933649720733445020919623203185130880020683978398312107195189195)
def q11EdgeS005G026082P03LogH3 : Rat := ((51169596004855053785224094127617287031140042631165 : Rat) / 352545271875624336215497262379745137622031620959279)
def q11EdgeS005G026082P03LogH4 : Rat := ((1534916778350327031125756 : Rat) / 13589207886498384509089017)
def q11EdgeS005G026082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G026082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G026082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G026082P03LogP1 : Rat := ((75014372884852923680929 : Rat) / 3706147605408650320660641)
def q11EdgeS005G026082P03LogP2 : Rat := ((5627156139307757547542331169863961474598303041 : Rat) / 13735530073076272839564828404405654712546686530881)
def q11EdgeS005G026082P03LogP3 : Rat := ((422117588915321509032706381424205636427773499208301371605386734405089 : Rat) / 50905901889350132335486234636526646414570273747117044290740766068367754721)
def q11EdgeS005G026082P03LogP4 : Rat := ((31664886216148986867047541117811355443582736344346803541247753270873644088760051396869847681 : Rat) / 188664786388382681092197427109652234044101116434422804596022913285580958766624488485590702566636161)
def q11EdgeS005G026082P03LogP5 : Rat := ((2375321581974639654651198930168539459519020749569065515331029023425082440123493636807636909391682140716810074575649 : Rat) / 699219546298238998808310198724791650496411278025246793705346456374294301659135185577009452047620485687034220850546600039201)
def q11EdgeS005G026082P03LogP6 : Rat := ((178183258871684360112625926575898165929130023300871810244079405908482404558453408162184753934026244425190624762900914347695769542749097921 : Rat) / 2591410847168141372957979979686471121391142277052689242417224558439368691807666588830216410020348034335004525283048344162472207241462457590817787841)
theorem q11EdgeS005G026082P03LogH6_exact : hsum (q11EdgeS005G026082P03LogY ^ 2) 6 0 = q11EdgeS005G026082P03LogH6 := by
  have hBridge1 : q11EdgeS005G026082P03LogY = N3.frac (-273887518673) (1925135736879) := by simp only [q11EdgeS005G026082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1925135736879 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1925135736879 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3706147605408650320660641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-273887518673 : Int) * (-273887518673 : Int) * (3706147605408650320660641 : Int) = (75014372884852923680929 : Int) * 1925135736879 * 1925135736879 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082P03LogY * q11EdgeS005G026082P03LogY) = N3.frac (75014372884852923680929) (3706147605408650320660641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P03LogY ^ 2) = (q11EdgeS005G026082P03LogY * q11EdgeS005G026082P03LogY) := pow_two q11EdgeS005G026082P03LogY
  have hBridge8 : (q11EdgeS005G026082P03LogY ^ 2) = N3.frac (75014372884852923680929) (3706147605408650320660641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082P03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G026082P03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G026082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G026082P03LogH5_exact : hsum (q11EdgeS005G026082P03LogY ^ 2) 5 1 = q11EdgeS005G026082P03LogH5 := by
  have hBridge1 : q11EdgeS005G026082P03LogY = N3.frac (-273887518673) (1925135736879) := by simp only [q11EdgeS005G026082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1925135736879 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1925135736879 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3706147605408650320660641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-273887518673 : Int) * (-273887518673 : Int) * (3706147605408650320660641 : Int) = (75014372884852923680929 : Int) * 1925135736879 * 1925135736879 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082P03LogY * q11EdgeS005G026082P03LogY) = N3.frac (75014372884852923680929) (3706147605408650320660641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P03LogY ^ 2) = (q11EdgeS005G026082P03LogY * q11EdgeS005G026082P03LogY) := pow_two q11EdgeS005G026082P03LogY
  have hBridge8 : (q11EdgeS005G026082P03LogY ^ 2) = N3.frac (75014372884852923680929) (3706147605408650320660641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082P03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G026082P03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G026082P03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G026082P03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3706147605408650320660641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (75014372884852923680929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3706147605408650320660641 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G026082P03LogY ^ 2) * q11EdgeS005G026082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G026082P03LogY ^ 2) * q11EdgeS005G026082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G026082P03LogY ^ 2) * q11EdgeS005G026082P03LogH6)) = q11EdgeS005G026082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G026082P03LogY ^ 2) 5 0 q11EdgeS005G026082P03LogH6 q11EdgeS005G026082P03LogH5 q11EdgeS005G026082P03LogH6_exact hBridge32
theorem q11EdgeS005G026082P03LogH4_exact : hsum (q11EdgeS005G026082P03LogY ^ 2) 4 2 = q11EdgeS005G026082P03LogH4 := by
  have hBridge1 : q11EdgeS005G026082P03LogY = N3.frac (-273887518673) (1925135736879) := by simp only [q11EdgeS005G026082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1925135736879 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1925135736879 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3706147605408650320660641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-273887518673 : Int) * (-273887518673 : Int) * (3706147605408650320660641 : Int) = (75014372884852923680929 : Int) * 1925135736879 * 1925135736879 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082P03LogY * q11EdgeS005G026082P03LogY) = N3.frac (75014372884852923680929) (3706147605408650320660641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P03LogY ^ 2) = (q11EdgeS005G026082P03LogY * q11EdgeS005G026082P03LogY) := pow_two q11EdgeS005G026082P03LogY
  have hBridge8 : (q11EdgeS005G026082P03LogY ^ 2) = N3.frac (75014372884852923680929) (3706147605408650320660641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082P03LogH4 = N3.frac (1534916778350327031125756) (13589207886498384509089017) := by simp only [q11EdgeS005G026082P03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G026082P03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G026082P03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3706147605408650320660641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (40767623659495153527267051 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (75014372884852923680929 : Int) * (1 : Int) * (40767623659495153527267051 : Int) = (75014372884852923680929 : Int) * 3706147605408650320660641 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G026082P03LogY ^ 2) * q11EdgeS005G026082P03LogH5) = N3.frac (75014372884852923680929) (40767623659495153527267051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (40767623659495153527267051 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (13589207886498384509089017 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 40767623659495153527267051 + (75014372884852923680929 : Int) * 9) * (13589207886498384509089017 : Int) = (1534916778350327031125756 : Int) * 9 * 40767623659495153527267051 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G026082P03LogY ^ 2) * q11EdgeS005G026082P03LogH5)) = N3.frac (1534916778350327031125756) (13589207886498384509089017) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13589207886498384509089017 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (13589207886498384509089017 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1534916778350327031125756 : Int) * 13589207886498384509089017 = (1534916778350327031125756 : Int) * 13589207886498384509089017 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G026082P03LogY ^ 2) * q11EdgeS005G026082P03LogH5)) = q11EdgeS005G026082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G026082P03LogY ^ 2) 4 1 q11EdgeS005G026082P03LogH5 q11EdgeS005G026082P03LogH4 q11EdgeS005G026082P03LogH5_exact hBridge32
theorem q11EdgeS005G026082P03LogH3_exact : hsum (q11EdgeS005G026082P03LogY ^ 2) 3 3 = q11EdgeS005G026082P03LogH3 := by
  have hBridge1 : q11EdgeS005G026082P03LogY = N3.frac (-273887518673) (1925135736879) := by simp only [q11EdgeS005G026082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1925135736879 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1925135736879 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3706147605408650320660641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-273887518673 : Int) * (-273887518673 : Int) * (3706147605408650320660641 : Int) = (75014372884852923680929 : Int) * 1925135736879 * 1925135736879 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082P03LogY * q11EdgeS005G026082P03LogY) = N3.frac (75014372884852923680929) (3706147605408650320660641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P03LogY ^ 2) = (q11EdgeS005G026082P03LogY * q11EdgeS005G026082P03LogY) := pow_two q11EdgeS005G026082P03LogY
  have hBridge8 : (q11EdgeS005G026082P03LogY ^ 2) = N3.frac (75014372884852923680929) (3706147605408650320660641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082P03LogH3 = N3.frac (51169596004855053785224094127617287031140042631165) (352545271875624336215497262379745137622031620959279) := by simp only [q11EdgeS005G026082P03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G026082P03LogH4 = N3.frac (1534916778350327031125756) (13589207886498384509089017) := by simp only [q11EdgeS005G026082P03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3706147605408650320660641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (13589207886498384509089017 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (50363610267946333745071037482820733946004517279897 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (75014372884852923680929 : Int) * (1534916778350327031125756 : Int) * (50363610267946333745071037482820733946004517279897 : Int) = (115140819558388577164722377828079012162217907324 : Int) * 3706147605408650320660641 * 13589207886498384509089017 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G026082P03LogY ^ 2) * q11EdgeS005G026082P03LogH4) = N3.frac (115140819558388577164722377828079012162217907324) (50363610267946333745071037482820733946004517279897) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (50363610267946333745071037482820733946004517279897 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (352545271875624336215497262379745137622031620959279 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 50363610267946333745071037482820733946004517279897 + (115140819558388577164722377828079012162217907324 : Int) * 7) * (352545271875624336215497262379745137622031620959279 : Int) = (51169596004855053785224094127617287031140042631165 : Int) * 7 * 50363610267946333745071037482820733946004517279897 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G026082P03LogY ^ 2) * q11EdgeS005G026082P03LogH4)) = N3.frac (51169596004855053785224094127617287031140042631165) (352545271875624336215497262379745137622031620959279) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (352545271875624336215497262379745137622031620959279 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (352545271875624336215497262379745137622031620959279 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (51169596004855053785224094127617287031140042631165 : Int) * 352545271875624336215497262379745137622031620959279 = (51169596004855053785224094127617287031140042631165 : Int) * 352545271875624336215497262379745137622031620959279 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G026082P03LogY ^ 2) * q11EdgeS005G026082P03LogH4)) = q11EdgeS005G026082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G026082P03LogY ^ 2) 3 2 q11EdgeS005G026082P03LogH4 q11EdgeS005G026082P03LogH3 q11EdgeS005G026082P03LogH4_exact hBridge32
theorem q11EdgeS005G026082P03LogH2_exact : hsum (q11EdgeS005G026082P03LogY ^ 2) 2 4 = q11EdgeS005G026082P03LogH2 := by
  have hBridge1 : q11EdgeS005G026082P03LogY = N3.frac (-273887518673) (1925135736879) := by simp only [q11EdgeS005G026082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1925135736879 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1925135736879 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3706147605408650320660641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-273887518673 : Int) * (-273887518673 : Int) * (3706147605408650320660641 : Int) = (75014372884852923680929 : Int) * 1925135736879 * 1925135736879 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082P03LogY * q11EdgeS005G026082P03LogY) = N3.frac (75014372884852923680929) (3706147605408650320660641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P03LogY ^ 2) = (q11EdgeS005G026082P03LogY * q11EdgeS005G026082P03LogY) := pow_two q11EdgeS005G026082P03LogY
  have hBridge8 : (q11EdgeS005G026082P03LogY ^ 2) = N3.frac (75014372884852923680929) (3706147605408650320660641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082P03LogH2 = N3.frac (1325777090935364117140110622361282921944401343111447339239370258591896799264) (6532924075799933649720733445020919623203185130880020683978398312107195189195) := by simp only [q11EdgeS005G026082P03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G026082P03LogH3 = N3.frac (51169596004855053785224094127617287031140042631165) (352545271875624336215497262379745137622031620959279) := by simp only [q11EdgeS005G026082P03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3706147605408650320660641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (352545271875624336215497262379745137622031620959279 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1306584815159986729944146689004183924640637026176004136795679662421439037839 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (75014372884852923680929 : Int) * (51169596004855053785224094127617287031140042631165 : Int) * (1306584815159986729944146689004183924640637026176004136795679662421439037839 : Int) = (3838455155075477439192786671419799460752863387088640488738119234091552285 : Int) * 3706147605408650320660641 * 352545271875624336215497262379745137622031620959279 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G026082P03LogY ^ 2) * q11EdgeS005G026082P03LogH3) = N3.frac (3838455155075477439192786671419799460752863387088640488738119234091552285) (1306584815159986729944146689004183924640637026176004136795679662421439037839) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1306584815159986729944146689004183924640637026176004136795679662421439037839 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (6532924075799933649720733445020919623203185130880020683978398312107195189195 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1306584815159986729944146689004183924640637026176004136795679662421439037839 + (3838455155075477439192786671419799460752863387088640488738119234091552285 : Int) * 5) * (6532924075799933649720733445020919623203185130880020683978398312107195189195 : Int) = (1325777090935364117140110622361282921944401343111447339239370258591896799264 : Int) * 5 * 1306584815159986729944146689004183924640637026176004136795679662421439037839 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G026082P03LogY ^ 2) * q11EdgeS005G026082P03LogH3)) = N3.frac (1325777090935364117140110622361282921944401343111447339239370258591896799264) (6532924075799933649720733445020919623203185130880020683978398312107195189195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6532924075799933649720733445020919623203185130880020683978398312107195189195 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6532924075799933649720733445020919623203185130880020683978398312107195189195 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1325777090935364117140110622361282921944401343111447339239370258591896799264 : Int) * 6532924075799933649720733445020919623203185130880020683978398312107195189195 = (1325777090935364117140110622361282921944401343111447339239370258591896799264 : Int) * 6532924075799933649720733445020919623203185130880020683978398312107195189195 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G026082P03LogY ^ 2) * q11EdgeS005G026082P03LogH3)) = q11EdgeS005G026082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G026082P03LogY ^ 2) 2 3 q11EdgeS005G026082P03LogH3 q11EdgeS005G026082P03LogH2 q11EdgeS005G026082P03LogH3_exact hBridge32
theorem q11EdgeS005G026082P03LogH1_exact : hsum (q11EdgeS005G026082P03LogY ^ 2) 1 5 = q11EdgeS005G026082P03LogH1 := by
  have hBridge1 : q11EdgeS005G026082P03LogY = N3.frac (-273887518673) (1925135736879) := by simp only [q11EdgeS005G026082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1925135736879 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1925135736879 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3706147605408650320660641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-273887518673 : Int) * (-273887518673 : Int) * (3706147605408650320660641 : Int) = (75014372884852923680929 : Int) * 1925135736879 * 1925135736879 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082P03LogY * q11EdgeS005G026082P03LogY) = N3.frac (75014372884852923680929) (3706147605408650320660641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P03LogY ^ 2) = (q11EdgeS005G026082P03LogY * q11EdgeS005G026082P03LogY) := pow_two q11EdgeS005G026082P03LogY
  have hBridge8 : (q11EdgeS005G026082P03LogY ^ 2) = N3.frac (75014372884852923680929) (3706147605408650320660641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082P03LogH1 = N3.frac (8170112643675768991401510250356351978383694119072767668799061852112553851846433038514085287426360921) (24211980919842444073498669812405370035659643275750926589822940538316223041716809355650806829384973995) := by simp only [q11EdgeS005G026082P03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G026082P03LogH2 = N3.frac (1325777090935364117140110622361282921944401343111447339239370258591896799264) (6532924075799933649720733445020919623203185130880020683978398312107195189195) := by simp only [q11EdgeS005G026082P03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3706147605408650320660641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (6532924075799933649720733445020919623203185130880020683978398312107195189195 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (24211980919842444073498669812405370035659643275750926589822940538316223041716809355650806829384973995 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (75014372884852923680929 : Int) * (1325777090935364117140110622361282921944401343111447339239370258591896799264 : Int) * (24211980919842444073498669812405370035659643275750926589822940538316223041716809355650806829384973995 : Int) = (99452337061620966901953646221228633163813027155792138858081672673812837940829919963816344298036256 : Int) * 3706147605408650320660641 * 6532924075799933649720733445020919623203185130880020683978398312107195189195 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G026082P03LogY ^ 2) * q11EdgeS005G026082P03LogH2) = N3.frac (99452337061620966901953646221228633163813027155792138858081672673812837940829919963816344298036256) (24211980919842444073498669812405370035659643275750926589822940538316223041716809355650806829384973995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (24211980919842444073498669812405370035659643275750926589822940538316223041716809355650806829384973995 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (24211980919842444073498669812405370035659643275750926589822940538316223041716809355650806829384973995 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 24211980919842444073498669812405370035659643275750926589822940538316223041716809355650806829384973995 + (99452337061620966901953646221228633163813027155792138858081672673812837940829919963816344298036256 : Int) * 3) * (24211980919842444073498669812405370035659643275750926589822940538316223041716809355650806829384973995 : Int) = (8170112643675768991401510250356351978383694119072767668799061852112553851846433038514085287426360921 : Int) * 3 * 24211980919842444073498669812405370035659643275750926589822940538316223041716809355650806829384973995 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G026082P03LogY ^ 2) * q11EdgeS005G026082P03LogH2)) = N3.frac (8170112643675768991401510250356351978383694119072767668799061852112553851846433038514085287426360921) (24211980919842444073498669812405370035659643275750926589822940538316223041716809355650806829384973995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24211980919842444073498669812405370035659643275750926589822940538316223041716809355650806829384973995 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (24211980919842444073498669812405370035659643275750926589822940538316223041716809355650806829384973995 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8170112643675768991401510250356351978383694119072767668799061852112553851846433038514085287426360921 : Int) * 24211980919842444073498669812405370035659643275750926589822940538316223041716809355650806829384973995 = (8170112643675768991401510250356351978383694119072767668799061852112553851846433038514085287426360921 : Int) * 24211980919842444073498669812405370035659643275750926589822940538316223041716809355650806829384973995 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G026082P03LogY ^ 2) * q11EdgeS005G026082P03LogH2)) = q11EdgeS005G026082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G026082P03LogY ^ 2) 1 4 q11EdgeS005G026082P03LogH2 q11EdgeS005G026082P03LogH1 q11EdgeS005G026082P03LogH2_exact hBridge32
theorem q11EdgeS005G026082P03LogH0_exact : hsum (q11EdgeS005G026082P03LogY ^ 2) 0 6 = q11EdgeS005G026082P03LogH0 := by
  have hBridge1 : q11EdgeS005G026082P03LogY = N3.frac (-273887518673) (1925135736879) := by simp only [q11EdgeS005G026082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1925135736879 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1925135736879 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3706147605408650320660641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-273887518673 : Int) * (-273887518673 : Int) * (3706147605408650320660641 : Int) = (75014372884852923680929 : Int) * 1925135736879 * 1925135736879 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082P03LogY * q11EdgeS005G026082P03LogY) = N3.frac (75014372884852923680929) (3706147605408650320660641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P03LogY ^ 2) = (q11EdgeS005G026082P03LogY * q11EdgeS005G026082P03LogY) := pow_two q11EdgeS005G026082P03LogY
  have hBridge8 : (q11EdgeS005G026082P03LogY ^ 2) = N3.frac (75014372884852923680929) (3706147605408650320660641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082P03LogH0 = N3.frac (90346050984637950489132561482956858915430509882243553700917939827969328542215386752572106670138923369636416476701913603606404) (89733175108274004847066475503014928480372780679906671858852795234701102046255682149049546346111295663169391675820147005030795) := by simp only [q11EdgeS005G026082P03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G026082P03LogH1 = N3.frac (8170112643675768991401510250356351978383694119072767668799061852112553851846433038514085287426360921) (24211980919842444073498669812405370035659643275750926589822940538316223041716809355650806829384973995) := by simp only [q11EdgeS005G026082P03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3706147605408650320660641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (24211980919842444073498669812405370035659643275750926589822940538316223041716809355650806829384973995 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (89733175108274004847066475503014928480372780679906671858852795234701102046255682149049546346111295663169391675820147005030795 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (75014372884852923680929 : Int) * (8170112643675768991401510250356351978383694119072767668799061852112553851846433038514085287426360921 : Int) * (89733175108274004847066475503014928480372780679906671858852795234701102046255682149049546346111295663169391675820147005030795 : Int) = (612875876363945642066085979941930435057729202336881842065144593268226495959704603522560324027627706467024800881766598575609 : Int) * 3706147605408650320660641 * 24211980919842444073498669812405370035659643275750926589822940538316223041716809355650806829384973995 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G026082P03LogY ^ 2) * q11EdgeS005G026082P03LogH1) = N3.frac (612875876363945642066085979941930435057729202336881842065144593268226495959704603522560324027627706467024800881766598575609) (89733175108274004847066475503014928480372780679906671858852795234701102046255682149049546346111295663169391675820147005030795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (89733175108274004847066475503014928480372780679906671858852795234701102046255682149049546346111295663169391675820147005030795 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (89733175108274004847066475503014928480372780679906671858852795234701102046255682149049546346111295663169391675820147005030795 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 89733175108274004847066475503014928480372780679906671858852795234701102046255682149049546346111295663169391675820147005030795 + (612875876363945642066085979941930435057729202336881842065144593268226495959704603522560324027627706467024800881766598575609 : Int) * 1) * (89733175108274004847066475503014928480372780679906671858852795234701102046255682149049546346111295663169391675820147005030795 : Int) = (90346050984637950489132561482956858915430509882243553700917939827969328542215386752572106670138923369636416476701913603606404 : Int) * 1 * 89733175108274004847066475503014928480372780679906671858852795234701102046255682149049546346111295663169391675820147005030795 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G026082P03LogY ^ 2) * q11EdgeS005G026082P03LogH1)) = N3.frac (90346050984637950489132561482956858915430509882243553700917939827969328542215386752572106670138923369636416476701913603606404) (89733175108274004847066475503014928480372780679906671858852795234701102046255682149049546346111295663169391675820147005030795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (89733175108274004847066475503014928480372780679906671858852795234701102046255682149049546346111295663169391675820147005030795 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (89733175108274004847066475503014928480372780679906671858852795234701102046255682149049546346111295663169391675820147005030795 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (90346050984637950489132561482956858915430509882243553700917939827969328542215386752572106670138923369636416476701913603606404 : Int) * 89733175108274004847066475503014928480372780679906671858852795234701102046255682149049546346111295663169391675820147005030795 = (90346050984637950489132561482956858915430509882243553700917939827969328542215386752572106670138923369636416476701913603606404 : Int) * 89733175108274004847066475503014928480372780679906671858852795234701102046255682149049546346111295663169391675820147005030795 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G026082P03LogY ^ 2) * q11EdgeS005G026082P03LogH1)) = q11EdgeS005G026082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G026082P03LogY ^ 2) 0 5 q11EdgeS005G026082P03LogH1 q11EdgeS005G026082P03LogH0 q11EdgeS005G026082P03LogH1_exact hBridge32
theorem q11EdgeS005G026082P03LogP0_exact : (q11EdgeS005G026082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G026082P03LogP0 := by
  have hBridge1 : q11EdgeS005G026082P03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G026082P03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G026082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G026082P03LogP1_exact : (q11EdgeS005G026082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G026082P03LogP1 := by
  have hBridge1 : q11EdgeS005G026082P03LogP1 = N3.frac (75014372884852923680929) (3706147605408650320660641) := by simp only [q11EdgeS005G026082P03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082P03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G026082P03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082P03LogY = N3.frac (-273887518673) (1925135736879) := by simp only [q11EdgeS005G026082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1925135736879 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1925135736879 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3706147605408650320660641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-273887518673 : Int) * (-273887518673 : Int) * (3706147605408650320660641 : Int) = (75014372884852923680929 : Int) * 1925135736879 * 1925135736879 := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082P03LogY * q11EdgeS005G026082P03LogY) = N3.frac (75014372884852923680929) (3706147605408650320660641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P03LogY ^ 2) = (q11EdgeS005G026082P03LogY * q11EdgeS005G026082P03LogY) := pow_two q11EdgeS005G026082P03LogY
  have hBridge10 : (q11EdgeS005G026082P03LogY ^ 2) = N3.frac (75014372884852923680929) (3706147605408650320660641) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3706147605408650320660641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3706147605408650320660641 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (75014372884852923680929 : Int) * (3706147605408650320660641 : Int) = (75014372884852923680929 : Int) * 1 * 3706147605408650320660641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082P03LogP0 * (q11EdgeS005G026082P03LogY ^ 2)) = N3.frac (75014372884852923680929) (3706147605408650320660641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3706147605408650320660641 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3706147605408650320660641 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (75014372884852923680929 : Int) * 3706147605408650320660641 = (75014372884852923680929 : Int) * 3706147605408650320660641 := by decide +kernel
  have hBridge19 : (q11EdgeS005G026082P03LogP0 * (q11EdgeS005G026082P03LogY ^ 2)) = q11EdgeS005G026082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P03LogY ^ 2) 0 q11EdgeS005G026082P03LogP0 q11EdgeS005G026082P03LogP1 q11EdgeS005G026082P03LogP0_exact hBridge19
theorem q11EdgeS005G026082P03LogP2_exact : (q11EdgeS005G026082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G026082P03LogP2 := by
  have hBridge1 : q11EdgeS005G026082P03LogP2 = N3.frac (5627156139307757547542331169863961474598303041) (13735530073076272839564828404405654712546686530881) := by simp only [q11EdgeS005G026082P03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082P03LogP1 = N3.frac (75014372884852923680929) (3706147605408650320660641) := by simp only [q11EdgeS005G026082P03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082P03LogY = N3.frac (-273887518673) (1925135736879) := by simp only [q11EdgeS005G026082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1925135736879 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1925135736879 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3706147605408650320660641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-273887518673 : Int) * (-273887518673 : Int) * (3706147605408650320660641 : Int) = (75014372884852923680929 : Int) * 1925135736879 * 1925135736879 := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082P03LogY * q11EdgeS005G026082P03LogY) = N3.frac (75014372884852923680929) (3706147605408650320660641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P03LogY ^ 2) = (q11EdgeS005G026082P03LogY * q11EdgeS005G026082P03LogY) := pow_two q11EdgeS005G026082P03LogY
  have hBridge10 : (q11EdgeS005G026082P03LogY ^ 2) = N3.frac (75014372884852923680929) (3706147605408650320660641) := hBridge9.trans hBridge8
  have hInt11 : (3706147605408650320660641 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3706147605408650320660641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (13735530073076272839564828404405654712546686530881 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (75014372884852923680929 : Int) * (75014372884852923680929 : Int) * (13735530073076272839564828404405654712546686530881 : Int) = (5627156139307757547542331169863961474598303041 : Int) * 3706147605408650320660641 * 3706147605408650320660641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082P03LogP1 * (q11EdgeS005G026082P03LogY ^ 2)) = N3.frac (5627156139307757547542331169863961474598303041) (13735530073076272839564828404405654712546686530881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13735530073076272839564828404405654712546686530881 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (13735530073076272839564828404405654712546686530881 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5627156139307757547542331169863961474598303041 : Int) * 13735530073076272839564828404405654712546686530881 = (5627156139307757547542331169863961474598303041 : Int) * 13735530073076272839564828404405654712546686530881 := by decide +kernel
  have hBridge19 : (q11EdgeS005G026082P03LogP1 * (q11EdgeS005G026082P03LogY ^ 2)) = q11EdgeS005G026082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P03LogY ^ 2) 1 q11EdgeS005G026082P03LogP1 q11EdgeS005G026082P03LogP2 q11EdgeS005G026082P03LogP1_exact hBridge19
theorem q11EdgeS005G026082P03LogP3_exact : (q11EdgeS005G026082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G026082P03LogP3 := by
  have hBridge1 : q11EdgeS005G026082P03LogP3 = N3.frac (422117588915321509032706381424205636427773499208301371605386734405089) (50905901889350132335486234636526646414570273747117044290740766068367754721) := by simp only [q11EdgeS005G026082P03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082P03LogP2 = N3.frac (5627156139307757547542331169863961474598303041) (13735530073076272839564828404405654712546686530881) := by simp only [q11EdgeS005G026082P03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082P03LogY = N3.frac (-273887518673) (1925135736879) := by simp only [q11EdgeS005G026082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1925135736879 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1925135736879 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3706147605408650320660641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-273887518673 : Int) * (-273887518673 : Int) * (3706147605408650320660641 : Int) = (75014372884852923680929 : Int) * 1925135736879 * 1925135736879 := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082P03LogY * q11EdgeS005G026082P03LogY) = N3.frac (75014372884852923680929) (3706147605408650320660641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P03LogY ^ 2) = (q11EdgeS005G026082P03LogY * q11EdgeS005G026082P03LogY) := pow_two q11EdgeS005G026082P03LogY
  have hBridge10 : (q11EdgeS005G026082P03LogY ^ 2) = N3.frac (75014372884852923680929) (3706147605408650320660641) := hBridge9.trans hBridge8
  have hInt11 : (13735530073076272839564828404405654712546686530881 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3706147605408650320660641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (50905901889350132335486234636526646414570273747117044290740766068367754721 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5627156139307757547542331169863961474598303041 : Int) * (75014372884852923680929 : Int) * (50905901889350132335486234636526646414570273747117044290740766068367754721 : Int) = (422117588915321509032706381424205636427773499208301371605386734405089 : Int) * 13735530073076272839564828404405654712546686530881 * 3706147605408650320660641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082P03LogP2 * (q11EdgeS005G026082P03LogY ^ 2)) = N3.frac (422117588915321509032706381424205636427773499208301371605386734405089) (50905901889350132335486234636526646414570273747117044290740766068367754721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (50905901889350132335486234636526646414570273747117044290740766068367754721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (50905901889350132335486234636526646414570273747117044290740766068367754721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (422117588915321509032706381424205636427773499208301371605386734405089 : Int) * 50905901889350132335486234636526646414570273747117044290740766068367754721 = (422117588915321509032706381424205636427773499208301371605386734405089 : Int) * 50905901889350132335486234636526646414570273747117044290740766068367754721 := by decide +kernel
  have hBridge19 : (q11EdgeS005G026082P03LogP2 * (q11EdgeS005G026082P03LogY ^ 2)) = q11EdgeS005G026082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P03LogY ^ 2) 2 q11EdgeS005G026082P03LogP2 q11EdgeS005G026082P03LogP3 q11EdgeS005G026082P03LogP2_exact hBridge19
theorem q11EdgeS005G026082P03LogP4_exact : (q11EdgeS005G026082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G026082P03LogP4 := by
  have hBridge1 : q11EdgeS005G026082P03LogP4 = N3.frac (31664886216148986867047541117811355443582736344346803541247753270873644088760051396869847681) (188664786388382681092197427109652234044101116434422804596022913285580958766624488485590702566636161) := by simp only [q11EdgeS005G026082P03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082P03LogP3 = N3.frac (422117588915321509032706381424205636427773499208301371605386734405089) (50905901889350132335486234636526646414570273747117044290740766068367754721) := by simp only [q11EdgeS005G026082P03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082P03LogY = N3.frac (-273887518673) (1925135736879) := by simp only [q11EdgeS005G026082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1925135736879 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1925135736879 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3706147605408650320660641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-273887518673 : Int) * (-273887518673 : Int) * (3706147605408650320660641 : Int) = (75014372884852923680929 : Int) * 1925135736879 * 1925135736879 := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082P03LogY * q11EdgeS005G026082P03LogY) = N3.frac (75014372884852923680929) (3706147605408650320660641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P03LogY ^ 2) = (q11EdgeS005G026082P03LogY * q11EdgeS005G026082P03LogY) := pow_two q11EdgeS005G026082P03LogY
  have hBridge10 : (q11EdgeS005G026082P03LogY ^ 2) = N3.frac (75014372884852923680929) (3706147605408650320660641) := hBridge9.trans hBridge8
  have hInt11 : (50905901889350132335486234636526646414570273747117044290740766068367754721 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3706147605408650320660641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (188664786388382681092197427109652234044101116434422804596022913285580958766624488485590702566636161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (422117588915321509032706381424205636427773499208301371605386734405089 : Int) * (75014372884852923680929 : Int) * (188664786388382681092197427109652234044101116434422804596022913285580958766624488485590702566636161 : Int) = (31664886216148986867047541117811355443582736344346803541247753270873644088760051396869847681 : Int) * 50905901889350132335486234636526646414570273747117044290740766068367754721 * 3706147605408650320660641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082P03LogP3 * (q11EdgeS005G026082P03LogY ^ 2)) = N3.frac (31664886216148986867047541117811355443582736344346803541247753270873644088760051396869847681) (188664786388382681092197427109652234044101116434422804596022913285580958766624488485590702566636161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (188664786388382681092197427109652234044101116434422804596022913285580958766624488485590702566636161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (188664786388382681092197427109652234044101116434422804596022913285580958766624488485590702566636161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (31664886216148986867047541117811355443582736344346803541247753270873644088760051396869847681 : Int) * 188664786388382681092197427109652234044101116434422804596022913285580958766624488485590702566636161 = (31664886216148986867047541117811355443582736344346803541247753270873644088760051396869847681 : Int) * 188664786388382681092197427109652234044101116434422804596022913285580958766624488485590702566636161 := by decide +kernel
  have hBridge19 : (q11EdgeS005G026082P03LogP3 * (q11EdgeS005G026082P03LogY ^ 2)) = q11EdgeS005G026082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P03LogY ^ 2) 3 q11EdgeS005G026082P03LogP3 q11EdgeS005G026082P03LogP4 q11EdgeS005G026082P03LogP3_exact hBridge19
theorem q11EdgeS005G026082P03LogP5_exact : (q11EdgeS005G026082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G026082P03LogP5 := by
  have hBridge1 : q11EdgeS005G026082P03LogP5 = N3.frac (2375321581974639654651198930168539459519020749569065515331029023425082440123493636807636909391682140716810074575649) (699219546298238998808310198724791650496411278025246793705346456374294301659135185577009452047620485687034220850546600039201) := by simp only [q11EdgeS005G026082P03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082P03LogP4 = N3.frac (31664886216148986867047541117811355443582736344346803541247753270873644088760051396869847681) (188664786388382681092197427109652234044101116434422804596022913285580958766624488485590702566636161) := by simp only [q11EdgeS005G026082P03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082P03LogY = N3.frac (-273887518673) (1925135736879) := by simp only [q11EdgeS005G026082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1925135736879 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1925135736879 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3706147605408650320660641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-273887518673 : Int) * (-273887518673 : Int) * (3706147605408650320660641 : Int) = (75014372884852923680929 : Int) * 1925135736879 * 1925135736879 := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082P03LogY * q11EdgeS005G026082P03LogY) = N3.frac (75014372884852923680929) (3706147605408650320660641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P03LogY ^ 2) = (q11EdgeS005G026082P03LogY * q11EdgeS005G026082P03LogY) := pow_two q11EdgeS005G026082P03LogY
  have hBridge10 : (q11EdgeS005G026082P03LogY ^ 2) = N3.frac (75014372884852923680929) (3706147605408650320660641) := hBridge9.trans hBridge8
  have hInt11 : (188664786388382681092197427109652234044101116434422804596022913285580958766624488485590702566636161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3706147605408650320660641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (699219546298238998808310198724791650496411278025246793705346456374294301659135185577009452047620485687034220850546600039201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (31664886216148986867047541117811355443582736344346803541247753270873644088760051396869847681 : Int) * (75014372884852923680929 : Int) * (699219546298238998808310198724791650496411278025246793705346456374294301659135185577009452047620485687034220850546600039201 : Int) = (2375321581974639654651198930168539459519020749569065515331029023425082440123493636807636909391682140716810074575649 : Int) * 188664786388382681092197427109652234044101116434422804596022913285580958766624488485590702566636161 * 3706147605408650320660641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082P03LogP4 * (q11EdgeS005G026082P03LogY ^ 2)) = N3.frac (2375321581974639654651198930168539459519020749569065515331029023425082440123493636807636909391682140716810074575649) (699219546298238998808310198724791650496411278025246793705346456374294301659135185577009452047620485687034220850546600039201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (699219546298238998808310198724791650496411278025246793705346456374294301659135185577009452047620485687034220850546600039201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (699219546298238998808310198724791650496411278025246793705346456374294301659135185577009452047620485687034220850546600039201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2375321581974639654651198930168539459519020749569065515331029023425082440123493636807636909391682140716810074575649 : Int) * 699219546298238998808310198724791650496411278025246793705346456374294301659135185577009452047620485687034220850546600039201 = (2375321581974639654651198930168539459519020749569065515331029023425082440123493636807636909391682140716810074575649 : Int) * 699219546298238998808310198724791650496411278025246793705346456374294301659135185577009452047620485687034220850546600039201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G026082P03LogP4 * (q11EdgeS005G026082P03LogY ^ 2)) = q11EdgeS005G026082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P03LogY ^ 2) 4 q11EdgeS005G026082P03LogP4 q11EdgeS005G026082P03LogP5 q11EdgeS005G026082P03LogP4_exact hBridge19
theorem q11EdgeS005G026082P03LogP6_exact : (q11EdgeS005G026082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G026082P03LogP6 := by
  have hBridge1 : q11EdgeS005G026082P03LogP6 = N3.frac (178183258871684360112625926575898165929130023300871810244079405908482404558453408162184753934026244425190624762900914347695769542749097921) (2591410847168141372957979979686471121391142277052689242417224558439368691807666588830216410020348034335004525283048344162472207241462457590817787841) := by simp only [q11EdgeS005G026082P03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082P03LogP5 = N3.frac (2375321581974639654651198930168539459519020749569065515331029023425082440123493636807636909391682140716810074575649) (699219546298238998808310198724791650496411278025246793705346456374294301659135185577009452047620485687034220850546600039201) := by simp only [q11EdgeS005G026082P03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082P03LogY = N3.frac (-273887518673) (1925135736879) := by simp only [q11EdgeS005G026082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1925135736879 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1925135736879 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3706147605408650320660641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-273887518673 : Int) * (-273887518673 : Int) * (3706147605408650320660641 : Int) = (75014372884852923680929 : Int) * 1925135736879 * 1925135736879 := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082P03LogY * q11EdgeS005G026082P03LogY) = N3.frac (75014372884852923680929) (3706147605408650320660641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P03LogY ^ 2) = (q11EdgeS005G026082P03LogY * q11EdgeS005G026082P03LogY) := pow_two q11EdgeS005G026082P03LogY
  have hBridge10 : (q11EdgeS005G026082P03LogY ^ 2) = N3.frac (75014372884852923680929) (3706147605408650320660641) := hBridge9.trans hBridge8
  have hInt11 : (699219546298238998808310198724791650496411278025246793705346456374294301659135185577009452047620485687034220850546600039201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3706147605408650320660641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2591410847168141372957979979686471121391142277052689242417224558439368691807666588830216410020348034335004525283048344162472207241462457590817787841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2375321581974639654651198930168539459519020749569065515331029023425082440123493636807636909391682140716810074575649 : Int) * (75014372884852923680929 : Int) * (2591410847168141372957979979686471121391142277052689242417224558439368691807666588830216410020348034335004525283048344162472207241462457590817787841 : Int) = (178183258871684360112625926575898165929130023300871810244079405908482404558453408162184753934026244425190624762900914347695769542749097921 : Int) * 699219546298238998808310198724791650496411278025246793705346456374294301659135185577009452047620485687034220850546600039201 * 3706147605408650320660641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082P03LogP5 * (q11EdgeS005G026082P03LogY ^ 2)) = N3.frac (178183258871684360112625926575898165929130023300871810244079405908482404558453408162184753934026244425190624762900914347695769542749097921) (2591410847168141372957979979686471121391142277052689242417224558439368691807666588830216410020348034335004525283048344162472207241462457590817787841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2591410847168141372957979979686471121391142277052689242417224558439368691807666588830216410020348034335004525283048344162472207241462457590817787841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2591410847168141372957979979686471121391142277052689242417224558439368691807666588830216410020348034335004525283048344162472207241462457590817787841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (178183258871684360112625926575898165929130023300871810244079405908482404558453408162184753934026244425190624762900914347695769542749097921 : Int) * 2591410847168141372957979979686471121391142277052689242417224558439368691807666588830216410020348034335004525283048344162472207241462457590817787841 = (178183258871684360112625926575898165929130023300871810244079405908482404558453408162184753934026244425190624762900914347695769542749097921 : Int) * 2591410847168141372957979979686471121391142277052689242417224558439368691807666588830216410020348034335004525283048344162472207241462457590817787841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G026082P03LogP5 * (q11EdgeS005G026082P03LogY ^ 2)) = q11EdgeS005G026082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P03LogY ^ 2) 5 q11EdgeS005G026082P03LogP5 q11EdgeS005G026082P03LogP6 q11EdgeS005G026082P03LogP5_exact hBridge19
def q11EdgeS005G026082P03LogPositive : QI := ⟨((-314990058429 : Rat) / 1099511627776), ((-157495029191 : Rat) / 549755813888)⟩
theorem q11EdgeS005G026082P03LogPositive_exact : logPos q11EdgeS005G026082P03LogArgument q11EdgeS005G026082P03LogK = q11EdgeS005G026082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G026082P03LogArgument q11EdgeS005G026082P03LogK q11EdgeS005G026082P03LogDown q11EdgeS005G026082P03LogUp q11EdgeS005G026082P03LogY q11EdgeS005G026082P03LogH0 q11EdgeS005G026082P03LogP6 q11EdgeS005G026082P03LogPositive
    q11EdgeS005G026082P03LogDown_exact q11EdgeS005G026082P03LogUp_exact q11EdgeS005G026082P03LogY_exact q11EdgeS005G026082P03LogH0_exact q11EdgeS005G026082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G026082P03LogDown = N3.frac (825624109103) (1099511627776) := by simp only [q11EdgeS005G026082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G026082P03LogUp = N3.frac (51601506819) (68719476736) := by simp only [q11EdgeS005G026082P03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G026082P03LogY = N3.frac (-273887518673) (1925135736879) := by simp only [q11EdgeS005G026082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G026082P03LogH0 = N3.frac (90346050984637950489132561482956858915430509882243553700917939827969328542215386752572106670138923369636416476701913603606404) (89733175108274004847066475503014928480372780679906671858852795234701102046255682149049546346111295663169391675820147005030795) := by simp only [q11EdgeS005G026082P03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G026082P03LogP6 = N3.frac (178183258871684360112625926575898165929130023300871810244079405908482404558453408162184753934026244425190624762900914347695769542749097921) (2591410847168141372957979979686471121391142277052689242417224558439368691807666588830216410020348034335004525283048344162472207241462457590817787841) := by simp only [q11EdgeS005G026082P03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (825624109103 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G026082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1925135736879 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-273887518673 : Int) * 1 < (0 : Int) * 1925135736879 := by decide +kernel
  have hBridge16 : q11EdgeS005G026082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G026082P03LogY) = N3.frac (273887518673) (1925135736879) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-273887518673) (1925135736879))
  have hInt18 : (1925135736879 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (89733175108274004847066475503014928480372780679906671858852795234701102046255682149049546346111295663169391675820147005030795 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (172748542184559416931097737018994046526199936822826385357941028633745205839131807396851304714501631152661043824428187391204064452412188805 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-273887518673 : Int) * (90346050984637950489132561482956858915430509882243553700917939827969328542215386752572106670138923369636416476701913603606404 : Int) * (172748542184559416931097737018994046526199936822826385357941028633745205839131807396851304714501631152661043824428187391204064452412188805 : Int) = (-24744655726086836700736743916735667267453400303206892345394040501873639878777288607983009696396622225905410098983500231562581695692381892 : Int) * 1925135736879 * 89733175108274004847066475503014928480372780679906671858852795234701102046255682149049546346111295663169391675820147005030795 := by decide +kernel
  have hBridge22 : (q11EdgeS005G026082P03LogY * q11EdgeS005G026082P03LogH0) = N3.frac (-24744655726086836700736743916735667267453400303206892345394040501873639878777288607983009696396622225905410098983500231562581695692381892) (172748542184559416931097737018994046526199936822826385357941028633745205839131807396851304714501631152661043824428187391204064452412188805) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (172748542184559416931097737018994046526199936822826385357941028633745205839131807396851304714501631152661043824428187391204064452412188805 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (172748542184559416931097737018994046526199936822826385357941028633745205839131807396851304714501631152661043824428187391204064452412188805 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-24744655726086836700736743916735667267453400303206892345394040501873639878777288607983009696396622225905410098983500231562581695692381892 : Int) * (172748542184559416931097737018994046526199936822826385357941028633745205839131807396851304714501631152661043824428187391204064452412188805 : Int) = (-49489311452173673401473487833471334534906800606413784690788081003747279757554577215966019392793244451810820197967000463125163391384763784 : Int) * 1 * 172748542184559416931097737018994046526199936822826385357941028633745205839131807396851304714501631152661043824428187391204064452412188805 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G026082P03LogY * q11EdgeS005G026082P03LogH0)) = N3.frac (-49489311452173673401473487833471334534906800606413784690788081003747279757554577215966019392793244451810820197967000463125163391384763784) (172748542184559416931097737018994046526199936822826385357941028633745205839131807396851304714501631152661043824428187391204064452412188805) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1925135736879 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (2591410847168141372957979979686471121391142277052689242417224558439368691807666588830216410020348034335004525283048344162472207241462457590817787841 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4988817630819273492442307552097044033666490147117358877009479863473189444746714469029206979125560712463558129524580860086601730786150428175713289059504221488239 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (273887518673 : Int) * (178183258871684360112625926575898165929130023300871810244079405908482404558453408162184753934026244425190624762900914347695769542749097921 : Int) * (4988817630819273492442307552097044033666490147117358877009479863473189444746714469029206979125560712463558129524580860086601730786150428175713289059504221488239 : Int) = (48802170641434443091308889848120235872661051651462453025404610973454221107595348148020867405581523230076459391333560376053298695162798228591792978833 : Int) * 1925135736879 * 2591410847168141372957979979686471121391142277052689242417224558439368691807666588830216410020348034335004525283048344162472207241462457590817787841 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G026082P03LogY) * q11EdgeS005G026082P03LogP6) = N3.frac (48802170641434443091308889848120235872661051651462453025404610973454221107595348148020867405581523230076459391333560376053298695162798228591792978833) (4988817630819273492442307552097044033666490147117358877009479863473189444746714469029206979125560712463558129524580860086601730786150428175713289059504221488239) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1925135736879 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1925135736879 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3706147605408650320660641 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-273887518673 : Int) * (-273887518673 : Int) * (3706147605408650320660641 : Int) = (75014372884852923680929 : Int) * 1925135736879 * 1925135736879 := by decide +kernel
  have hBridge37 : (q11EdgeS005G026082P03LogY * q11EdgeS005G026082P03LogY) = N3.frac (75014372884852923680929) (3706147605408650320660641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G026082P03LogY ^ 2) = (q11EdgeS005G026082P03LogY * q11EdgeS005G026082P03LogY) := pow_two q11EdgeS005G026082P03LogY
  have hBridge39 : (q11EdgeS005G026082P03LogY ^ 2) = N3.frac (75014372884852923680929) (3706147605408650320660641) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3706147605408650320660641 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3706147605408650320660641 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3706147605408650320660641 - (75014372884852923680929 : Int) * 1) * (3706147605408650320660641 : Int) = (3631133232523797396979712 : Int) * 1 * 3706147605408650320660641 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G026082P03LogY ^ 2)) = N3.frac (3631133232523797396979712) (3706147605408650320660641) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4988817630819273492442307552097044033666490147117358877009479863473189444746714469029206979125560712463558129524580860086601730786150428175713289059504221488239 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3706147605408650320660641 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (4887841343348515424613230967944199577432833191017748976881261693636904124011960385385261325426209598652024244747997817554059884974971625365414451175488328040448 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3631133232523797396979712 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (48802170641434443091308889848120235872661051651462453025404610973454221107595348148020867405581523230076459391333560376053298695162798228591792978833 : Int) * 3706147605408650320660641 * (4887841343348515424613230967944199577432833191017748976881261693636904124011960385385261325426209598652024244747997817554059884974971625365414451175488328040448 : Int) = (48802170641434443091308889848120235872661051651462453025404610973454221107595348148020867405581523230076459391333560376053298695162798228591792978833 : Int) * 4988817630819273492442307552097044033666490147117358877009479863473189444746714469029206979125560712463558129524580860086601730786150428175713289059504221488239 * (3631133232523797396979712 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G026082P03LogY) * q11EdgeS005G026082P03LogP6) / ((1 : Rat) - (q11EdgeS005G026082P03LogY ^ 2))) = N3.frac (48802170641434443091308889848120235872661051651462453025404610973454221107595348148020867405581523230076459391333560376053298695162798228591792978833) (4887841343348515424613230967944199577432833191017748976881261693636904124011960385385261325426209598652024244747997817554059884974971625365414451175488328040448) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (4887841343348515424613230967944199577432833191017748976881261693636904124011960385385261325426209598652024244747997817554059884974971625365414451175488328040448 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2443920671674257712306615483972099788716416595508874488440630846818452062005980192692630662713104799326012122373998908777029942487485812682707225587744164020224 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (48802170641434443091308889848120235872661051651462453025404610973454221107595348148020867405581523230076459391333560376053298695162798228591792978833 : Int) * (2443920671674257712306615483972099788716416595508874488440630846818452062005980192692630662713104799326012122373998908777029942487485812682707225587744164020224 : Int) = (48802170641434443091308889848120235872661051651462453025404610973454221107595348148020867405581523230076459391333560376053298695162798228591792978833 : Int) * 1 * 4887841343348515424613230967944199577432833191017748976881261693636904124011960385385261325426209598652024244747997817554059884974971625365414451175488328040448 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G026082P03LogY) * q11EdgeS005G026082P03LogP6) / ((1 : Rat) - (q11EdgeS005G026082P03LogY ^ 2)))) = N3.frac (48802170641434443091308889848120235872661051651462453025404610973454221107595348148020867405581523230076459391333560376053298695162798228591792978833) (2443920671674257712306615483972099788716416595508874488440630846818452062005980192692630662713104799326012122373998908777029942487485812682707225587744164020224) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge61 : (q11EdgeS005G026082P03LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G026082P03LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge62 : (q11EdgeS005G026082P03LogK : Rat) = N3.frac (0) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G026082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((51601506819 : Int) * 1099511627776 - (825624109103 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G026082P03LogUp - q11EdgeS005G026082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (825624109103 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (825624109103 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (825624109103 : Int) = (1 : Int) * 1099511627776 * (825624109103 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G026082P03LogUp - q11EdgeS005G026082P03LogDown) / q11EdgeS005G026082P03LogDown) = N3.frac (1) (825624109103) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (172748542184559416931097737018994046526199936822826385357941028633745205839131807396851304714501631152661043824428187391204064452412188805 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (2443920671674257712306615483972099788716416595508874488440630846818452062005980192692630662713104799326012122373998908777029942487485812682707225587744164020224 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (940909458594589219238046961329258418655820389270916678049642876025104043872302374186662805144545347740514667113989579879156527857682037882842281851281503147786240 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-49489311452173673401473487833471334534906800606413784690788081003747279757554577215966019392793244451810820197967000463125163391384763784 : Int) * 2443920671674257712306615483972099788716416595508874488440630846818452062005980192692630662713104799326012122373998908777029942487485812682707225587744164020224 - (48802170641434443091308889848120235872661051651462453025404610973454221107595348148020867405581523230076459391333560376053298695162798228591792978833 : Int) * 172748542184559416931097737018994046526199936822826385357941028633745205839131807396851304714501631152661043824428187391204064452412188805) * (940909458594589219238046961329258418655820389270916678049642876025104043872302374186662805144545347740514667113989579879156527857682037882842281851281503147786240 : Int) = (-269553425221851400657809781202069463823731852941597155826523271350978257077537763393481370766035911606012379243004943516220880215070678255783104420959824537376017 : Int) * 172748542184559416931097737018994046526199936822826385357941028633745205839131807396851304714501631152661043824428187391204064452412188805 * 2443920671674257712306615483972099788716416595508874488440630846818452062005980192692630662713104799326012122373998908777029942487485812682707225587744164020224 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G026082P03LogY * q11EdgeS005G026082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G026082P03LogY) * q11EdgeS005G026082P03LogP6) / ((1 : Rat) - (q11EdgeS005G026082P03LogY ^ 2))))) = N3.frac (-269553425221851400657809781202069463823731852941597155826523271350978257077537763393481370766035911606012379243004943516220880215070678255783104420959824537376017) (940909458594589219238046961329258418655820389270916678049642876025104043872302374186662805144545347740514667113989579879156527857682037882842281851281503147786240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G026082P03LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (940909458594589219238046961329258418655820389270916678049642876025104043872302374186662805144545347740514667113989579879156527857682037882842281851281503147786240 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (940909458594589219238046961329258418655820389270916678049642876025104043872302374186662805144545347740514667113989579879156527857682037882842281851281503147786240 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-269553425221851400657809781202069463823731852941597155826523271350978257077537763393481370766035911606012379243004943516220880215070678255783104420959824537376017 : Int) * 1 + (0 : Int) * 940909458594589219238046961329258418655820389270916678049642876025104043872302374186662805144545347740514667113989579879156527857682037882842281851281503147786240) * (940909458594589219238046961329258418655820389270916678049642876025104043872302374186662805144545347740514667113989579879156527857682037882842281851281503147786240 : Int) = (-269553425221851400657809781202069463823731852941597155826523271350978257077537763393481370766035911606012379243004943516220880215070678255783104420959824537376017 : Int) * 940909458594589219238046961329258418655820389270916678049642876025104043872302374186662805144545347740514667113989579879156527857682037882842281851281503147786240 * 1 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G026082P03LogY * q11EdgeS005G026082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G026082P03LogY) * q11EdgeS005G026082P03LogP6) / ((1 : Rat) - (q11EdgeS005G026082P03LogY ^ 2))))) + ((q11EdgeS005G026082P03LogK : Rat) * L2.lo)) = N3.frac (-269553425221851400657809781202069463823731852941597155826523271350978257077537763393481370766035911606012379243004943516220880215070678255783104420959824537376017) (940909458594589219238046961329258418655820389270916678049642876025104043872302374186662805144545347740514667113989579879156527857682037882842281851281503147786240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (172748542184559416931097737018994046526199936822826385357941028633745205839131807396851304714501631152661043824428187391204064452412188805 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (2443920671674257712306615483972099788716416595508874488440630846818452062005980192692630662713104799326012122373998908777029942487485812682707225587744164020224 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (940909458594589219238046961329258418655820389270916678049642876025104043872302374186662805144545347740514667113989579879156527857682037882842281851281503147786240 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-49489311452173673401473487833471334534906800606413784690788081003747279757554577215966019392793244451810820197967000463125163391384763784 : Int) * 2443920671674257712306615483972099788716416595508874488440630846818452062005980192692630662713104799326012122373998908777029942487485812682707225587744164020224 + (48802170641434443091308889848120235872661051651462453025404610973454221107595348148020867405581523230076459391333560376053298695162798228591792978833 : Int) * 172748542184559416931097737018994046526199936822826385357941028633745205839131807396851304714501631152661043824428187391204064452412188805) * (940909458594589219238046961329258418655820389270916678049642876025104043872302374186662805144545347740514667113989579879156527857682037882842281851281503147786240 : Int) = (-269553425184273729263905260021761618640679271319648146054897182521416706627978013140632952692059843703714606355846069784894038725509638260507749784944143943674607 : Int) * 172748542184559416931097737018994046526199936822826385357941028633745205839131807396851304714501631152661043824428187391204064452412188805 * 2443920671674257712306615483972099788716416595508874488440630846818452062005980192692630662713104799326012122373998908777029942487485812682707225587744164020224 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G026082P03LogY * q11EdgeS005G026082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G026082P03LogY) * q11EdgeS005G026082P03LogP6) / ((1 : Rat) - (q11EdgeS005G026082P03LogY ^ 2))))) = N3.frac (-269553425184273729263905260021761618640679271319648146054897182521416706627978013140632952692059843703714606355846069784894038725509638260507749784944143943674607) (940909458594589219238046961329258418655820389270916678049642876025104043872302374186662805144545347740514667113989579879156527857682037882842281851281503147786240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (940909458594589219238046961329258418655820389270916678049642876025104043872302374186662805144545347740514667113989579879156527857682037882842281851281503147786240 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (825624109103 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (940909458594589219238046961329258418655820389270916678049642876025104043872302374186662805144545347740514667113989579879156527857682037882842281851281503147786240 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-269553425184273729263905260021761618640679271319648146054897182521416706627978013140632952692059843703714606355846069784894038725509638260507749784944143943674607 : Int) * 825624109103 + (1 : Int) * 940909458594589219238046961329258418655820389270916678049642876025104043872302374186662805144545347740514667113989579879156527857682037882842281851281503147786240) * (940909458594589219238046961329258418655820389270916678049642876025104043872302374186662805144545347740514667113989579879156527857682037882842281851281503147786240 : Int) = (-269553425183134095079025604456621814277093446612091695030291017317348994671172583041060432730762670332132579927318452812197756873484118621643796122128012378188527 : Int) * 940909458594589219238046961329258418655820389270916678049642876025104043872302374186662805144545347740514667113989579879156527857682037882842281851281503147786240 * 825624109103 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G026082P03LogY * q11EdgeS005G026082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G026082P03LogY) * q11EdgeS005G026082P03LogP6) / ((1 : Rat) - (q11EdgeS005G026082P03LogY ^ 2))))) + ((q11EdgeS005G026082P03LogUp - q11EdgeS005G026082P03LogDown) / q11EdgeS005G026082P03LogDown)) = N3.frac (-269553425183134095079025604456621814277093446612091695030291017317348994671172583041060432730762670332132579927318452812197756873484118621643796122128012378188527) (940909458594589219238046961329258418655820389270916678049642876025104043872302374186662805144545347740514667113989579879156527857682037882842281851281503147786240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G026082P03LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (940909458594589219238046961329258418655820389270916678049642876025104043872302374186662805144545347740514667113989579879156527857682037882842281851281503147786240 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (940909458594589219238046961329258418655820389270916678049642876025104043872302374186662805144545347740514667113989579879156527857682037882842281851281503147786240 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-269553425183134095079025604456621814277093446612091695030291017317348994671172583041060432730762670332132579927318452812197756873484118621643796122128012378188527 : Int) * 1 + (0 : Int) * 940909458594589219238046961329258418655820389270916678049642876025104043872302374186662805144545347740514667113989579879156527857682037882842281851281503147786240) * (940909458594589219238046961329258418655820389270916678049642876025104043872302374186662805144545347740514667113989579879156527857682037882842281851281503147786240 : Int) = (-269553425183134095079025604456621814277093446612091695030291017317348994671172583041060432730762670332132579927318452812197756873484118621643796122128012378188527 : Int) * 940909458594589219238046961329258418655820389270916678049642876025104043872302374186662805144545347740514667113989579879156527857682037882842281851281503147786240 * 1 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G026082P03LogY * q11EdgeS005G026082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G026082P03LogY) * q11EdgeS005G026082P03LogP6) / ((1 : Rat) - (q11EdgeS005G026082P03LogY ^ 2))))) + ((q11EdgeS005G026082P03LogUp - q11EdgeS005G026082P03LogDown) / q11EdgeS005G026082P03LogDown)) + ((q11EdgeS005G026082P03LogK : Rat) * L2.hi)) = N3.frac (-269553425183134095079025604456621814277093446612091695030291017317348994671172583041060432730762670332132579927318452812197756873484118621643796122128012378188527) (940909458594589219238046961329258418655820389270916678049642876025104043872302374186662805144545347740514667113989579879156527857682037882842281851281503147786240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (940909458594589219238046961329258418655820389270916678049642876025104043872302374186662805144545347740514667113989579879156527857682037882842281851281503147786240 : Nat) := by decide +kernel
  have hInt114 : (-314990058429 : Int) * 940909458594589219238046961329258418655820389270916678049642876025104043872302374186662805144545347740514667113989579879156527857682037882842281851281503147786240 ≤ (-269553425221851400657809781202069463823731852941597155826523271350978257077537763393481370766035911606012379243004943516220880215070678255783104420959824537376017 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (-269553425221851400657809781202069463823731852941597155826523271350978257077537763393481370766035911606012379243004943516220880215070678255783104420959824537376017 : Int) * 1099511627776 < ((-314990058429 : Int)+1) * 940909458594589219238046961329258418655820389270916678049642876025104043872302374186662805144545347740514667113989579879156527857682037882842281851281503147786240 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G026082P03LogY * q11EdgeS005G026082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G026082P03LogY) * q11EdgeS005G026082P03LogP6) / ((1 : Rat) - (q11EdgeS005G026082P03LogY ^ 2))))) + ((q11EdgeS005G026082P03LogK : Rat) * L2.lo))) = N3.frac (-314990058429) 1099511627776 := root129_rdn_cert (-314990058429 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (940909458594589219238046961329258418655820389270916678049642876025104043872302374186662805144545347740514667113989579879156527857682037882842281851281503147786240 : Nat) := by decide +kernel
  have hInt118 : ((-314990058382 : Int)-1) * 940909458594589219238046961329258418655820389270916678049642876025104043872302374186662805144545347740514667113989579879156527857682037882842281851281503147786240 < (-269553425183134095079025604456621814277093446612091695030291017317348994671172583041060432730762670332132579927318452812197756873484118621643796122128012378188527 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (-269553425183134095079025604456621814277093446612091695030291017317348994671172583041060432730762670332132579927318452812197756873484118621643796122128012378188527 : Int) * 1099511627776 ≤ (-314990058382 : Int) * 940909458594589219238046961329258418655820389270916678049642876025104043872302374186662805144545347740514667113989579879156527857682037882842281851281503147786240 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G026082P03LogY * q11EdgeS005G026082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G026082P03LogY) * q11EdgeS005G026082P03LogP6) / ((1 : Rat) - (q11EdgeS005G026082P03LogY ^ 2))))) + ((q11EdgeS005G026082P03LogUp - q11EdgeS005G026082P03LogDown) / q11EdgeS005G026082P03LogDown)) + ((q11EdgeS005G026082P03LogK : Rat) * L2.hi))) = N3.frac (-314990058382) 1099511627776 := root129_rup_cert (-314990058382 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G026082P03LogPositive.lo = N3.frac (-314990058429) (1099511627776) := by simp only [q11EdgeS005G026082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G026082P03LogPositive.hi = N3.frac (-157495029191) (549755813888) := by simp only [q11EdgeS005G026082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (-314990058429 : Int) * 1099511627776 = (-314990058429 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G026082P03LogY * q11EdgeS005G026082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G026082P03LogY) * q11EdgeS005G026082P03LogP6) / ((1 : Rat) - (q11EdgeS005G026082P03LogY ^ 2))))) + ((q11EdgeS005G026082P03LogK : Rat) * L2.lo))) = q11EdgeS005G026082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (-314990058382 : Int) * 549755813888 = (-157495029191 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G026082P03LogY * q11EdgeS005G026082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G026082P03LogY) * q11EdgeS005G026082P03LogP6) / ((1 : Rat) - (q11EdgeS005G026082P03LogY ^ 2))))) + ((q11EdgeS005G026082P03LogUp - q11EdgeS005G026082P03LogDown) / q11EdgeS005G026082P03LogDown)) + ((q11EdgeS005G026082P03LogK : Rat) * L2.hi))) = q11EdgeS005G026082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G026082P03LogValue : QI := ⟨((-314990058429 : Rat) / 1099511627776), ((-157495029191 : Rat) / 549755813888)⟩
theorem q11EdgeS005G026082P03LogValue_exact : logI q11EdgeS005G026082P03LogArgument = q11EdgeS005G026082P03LogValue := by
  refine q11LogI082_exact q11EdgeS005G026082P03LogArgument q11EdgeS005G026082P03LogK q11EdgeS005G026082P03LogPositive q11EdgeS005G026082P03LogValue q11EdgeS005G026082P03LogK_exact q11EdgeS005G026082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G026082P03LogArgument = N3.frac (6547739133705820601537037659589380672968081) (8719846276014503454396155651182165501562500) := by simp only [q11EdgeS005G026082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (8719846276014503454396155651182165501562500 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 8719846276014503454396155651182165501562500 < (6547739133705820601537037659589380672968081 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G026082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G026082P03LogPositive.lo = N3.frac (-314990058429) (1099511627776) := by simp only [q11EdgeS005G026082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G026082P03LogPositive.hi = N3.frac (-157495029191) (549755813888) := by simp only [q11EdgeS005G026082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G026082P03LogValue.lo = N3.frac (-314990058429) (1099511627776) := by simp only [q11EdgeS005G026082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G026082P03LogValue.hi = N3.frac (-157495029191) (549755813888) := by simp only [q11EdgeS005G026082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-314990058429 : Int) * 1099511627776 = (-314990058429 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G026082P03LogPositive.lo = q11EdgeS005G026082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-157495029191 : Int) * 549755813888 = (-157495029191 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G026082P03LogPositive.hi = q11EdgeS005G026082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G026082P03AtanMagnitude : Rat := ((1490180489678694276009 : Rat) / 2080168560931250000000)
def q11EdgeS005G026082P03AtanReduced : Rat := ((1490180489678694276009 : Rat) / 2080168560931250000000)
def q11EdgeS005G026082P03AtanRatio : Rat := ((-279783724078972895964 : Rat) / 12791215712761082828027)
def q11EdgeS005G026082P03AtanDown : Rat := ((-12024871787 : Rat) / 549755813888)
def q11EdgeS005G026082P03AtanUp : Rat := ((-24049743573 : Rat) / 1099511627776)
def q11EdgeS005G026082P03AtanIndex : Nat := 3
theorem q11EdgeS005G026082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G026082P03AtanArgument = q11EdgeS005G026082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS005G026082P03AtanArgument = N3.frac (-1490180489678694276009) (2080168560931250000000) := by simp only [q11EdgeS005G026082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (2080168560931250000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-1490180489678694276009 : Int) * 1 < (0 : Int) * 2080168560931250000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G026082P03AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G026082P03AtanArgument) = N3.frac (1490180489678694276009) (2080168560931250000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-1490180489678694276009) (2080168560931250000000))
  have hBridge8 : q11EdgeS005G026082P03AtanMagnitude = N3.frac (1490180489678694276009) (2080168560931250000000) := by simp only [q11EdgeS005G026082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (2080168560931250000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2080168560931250000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1490180489678694276009 : Int) * 2080168560931250000000 = (1490180489678694276009 : Int) * 2080168560931250000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G026082P03AtanArgument) = q11EdgeS005G026082P03AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G026082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS005G026082P03AtanMagnitude = q11EdgeS005G026082P03AtanReduced := by
  have hBridge1 : q11EdgeS005G026082P03AtanMagnitude = N3.frac (1490180489678694276009) (2080168560931250000000) := by simp only [q11EdgeS005G026082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (2080168560931250000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (1490180489678694276009 : Int) * 1 ≤ (1 : Int) * 2080168560931250000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G026082P03AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G026082P03AtanReduced = N3.frac (1490180489678694276009) (2080168560931250000000) := by simp only [q11EdgeS005G026082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (2080168560931250000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (2080168560931250000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1490180489678694276009 : Int) * 2080168560931250000000 = (1490180489678694276009 : Int) * 2080168560931250000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G026082P03AtanMagnitude = q11EdgeS005G026082P03AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G026082P03AtanIndex_exact : atIdx q11EdgeS005G026082P03AtanReduced = q11EdgeS005G026082P03AtanIndex := by
  have hBridge1 : q11EdgeS005G026082P03AtanReduced = N3.frac (1490180489678694276009) (2080168560931250000000) := by simp only [q11EdgeS005G026082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (2080168560931250000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 2080168560931250000000 ≤ (1490180489678694276009 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G026082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (2080168560931250000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 2080168560931250000000 ≤ (1490180489678694276009 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G026082P03AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (2080168560931250000000 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 2080168560931250000000 ≤ (1490180489678694276009 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G026082P03AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G026082P03AtanIndex]
theorem q11EdgeS005G026082P03AtanRatio_exact : (q11EdgeS005G026082P03AtanReduced - (q11EdgeS005G026082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS005G026082P03AtanReduced * ((q11EdgeS005G026082P03AtanIndex : Rat) / 4)) = q11EdgeS005G026082P03AtanRatio := by
  have hBridge1 : q11EdgeS005G026082P03AtanReduced = N3.frac (1490180489678694276009) (2080168560931250000000) := by simp only [q11EdgeS005G026082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G026082P03AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G026082P03AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G026082P03AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G026082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2080168560931250000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2080168560931250000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((1490180489678694276009 : Int) * 4 - (3 : Int) * 2080168560931250000000) * (2080168560931250000000 : Int) = (-69945931019743223991 : Int) * 2080168560931250000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G026082P03AtanReduced - ((q11EdgeS005G026082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-69945931019743223991) (2080168560931250000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2080168560931250000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1490180489678694276009 : Int) * (3 : Int) * (8320674243725000000000 : Int) = (4470541469036082828027 : Int) * 2080168560931250000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G026082P03AtanReduced * ((q11EdgeS005G026082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (4470541469036082828027) (8320674243725000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 8320674243725000000000 + (4470541469036082828027 : Int) * 1) * (8320674243725000000000 : Int) = (12791215712761082828027 : Int) * 1 * 8320674243725000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G026082P03AtanReduced * ((q11EdgeS005G026082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (12791215712761082828027) (8320674243725000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2080168560931250000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (12791215712761082828027 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (12791215712761082828027 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-69945931019743223991 : Int) * 8320674243725000000000 * (12791215712761082828027 : Int) = (-279783724078972895964 : Int) * 2080168560931250000000 * (12791215712761082828027 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G026082P03AtanReduced - ((q11EdgeS005G026082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G026082P03AtanReduced * ((q11EdgeS005G026082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-279783724078972895964) (12791215712761082828027) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G026082P03AtanRatio = N3.frac (-279783724078972895964) (12791215712761082828027) := by simp only [q11EdgeS005G026082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (12791215712761082828027 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (12791215712761082828027 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-279783724078972895964 : Int) * 12791215712761082828027 = (-279783724078972895964 : Int) * 12791215712761082828027 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G026082P03AtanReduced - ((q11EdgeS005G026082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G026082P03AtanReduced * ((q11EdgeS005G026082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G026082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G026082P03AtanDown_exact : rdn q11EdgeS005G026082P03AtanRatio = q11EdgeS005G026082P03AtanDown := by
  have hBridge1 : q11EdgeS005G026082P03AtanRatio = N3.frac (-279783724078972895964) (12791215712761082828027) := by simp only [q11EdgeS005G026082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (12791215712761082828027 : Nat) := by decide +kernel
  have hInt3 : (-24049743574 : Int) * 12791215712761082828027 ≤ (-279783724078972895964 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-279783724078972895964 : Int) * 1099511627776 < ((-24049743574 : Int)+1) * 12791215712761082828027 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G026082P03AtanRatio) = N3.frac (-24049743574) 1099511627776 := root129_rdn_cert (-24049743574 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G026082P03AtanDown = N3.frac (-12024871787) (549755813888) := by simp only [q11EdgeS005G026082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-24049743574 : Int) * 549755813888 = (-12024871787 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G026082P03AtanRatio) = q11EdgeS005G026082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G026082P03AtanUp_exact : rup q11EdgeS005G026082P03AtanRatio = q11EdgeS005G026082P03AtanUp := by
  have hBridge1 : q11EdgeS005G026082P03AtanRatio = N3.frac (-279783724078972895964) (12791215712761082828027) := by simp only [q11EdgeS005G026082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (12791215712761082828027 : Nat) := by decide +kernel
  have hInt3 : ((-24049743573 : Int)-1) * 12791215712761082828027 < (-279783724078972895964 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-279783724078972895964 : Int) * 1099511627776 ≤ (-24049743573 : Int) * 12791215712761082828027 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G026082P03AtanRatio) = N3.frac (-24049743573) 1099511627776 := root129_rup_cert (-24049743573 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G026082P03AtanUp = N3.frac (-24049743573) (1099511627776) := by simp only [q11EdgeS005G026082P03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-24049743573 : Int) * 1099511627776 = (-24049743573 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G026082P03AtanRatio) = q11EdgeS005G026082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G026082P03AtanH0 : Rat := ((8736395811420230247914525645029596834184558783846100313107816201867845330028832696844668004123670473265228516310888980797 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS005G026082P03AtanH1 : Rat := ((9634207316514467656897614602609306771009095631705705672370273638808295346858158465860698657057627 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS005G026082P03AtanH2 : Rat := ((19125105297483035673986207282150122226761344491725175529957106136413679437 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS005G026082P03AtanH3 : Rat := ((9039677649965979892388749915959390513279957781135 : Rat) / (693 * 2 ^ 156))
def q11EdgeS005G026082P03AtanH4 : Rat := ((3323244626066786133281663 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G026082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G026082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G026082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G026082P03AtanP1 : Rat := ((144597541493788573369 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G026082P03AtanP2 : Rat := ((20908449006047908209938126447792296010161 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G026082P03AtanP3 : Rat := ((3023310322722774861405647494349840888229477120587350918002409 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G026082P03AtanP4 : Rat := ((437163239838505760764922413694269760413955655743668710114894962623651039415245921 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G026082P03AtanP5 : Rat := ((63212729712107382650167805636775185982582623828621615928950702190465252412755862097828532318886477849 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G026082P03AtanP6 : Rat := ((9140405307482089082462030497802574216735611923065811385276554726236602044589434995942309495928463041642432580722929803281 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G026082P03AtanH6_exact : hsum (-q11EdgeS005G026082P03AtanDown ^ 2) 6 0 = q11EdgeS005G026082P03AtanH6 := by
  have hBridge1 : q11EdgeS005G026082P03AtanDown = N3.frac (-12024871787) (549755813888) := by simp only [q11EdgeS005G026082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12024871787 : Int) * (-12024871787 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (144597541493788573369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G026082P03AtanDown * q11EdgeS005G026082P03AtanDown) = N3.frac (144597541493788573369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P03AtanDown ^ 2) = (q11EdgeS005G026082P03AtanDown * q11EdgeS005G026082P03AtanDown) := pow_two q11EdgeS005G026082P03AtanDown
  have hBridge8 : (q11EdgeS005G026082P03AtanDown ^ 2) = N3.frac (144597541493788573369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082P03AtanDown ^ 2)) = N3.frac (-144597541493788573369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (144597541493788573369) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082P03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G026082P03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G026082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G026082P03AtanH5_exact : hsum (-q11EdgeS005G026082P03AtanDown ^ 2) 5 1 = q11EdgeS005G026082P03AtanH5 := by
  have hBridge1 : q11EdgeS005G026082P03AtanDown = N3.frac (-12024871787) (549755813888) := by simp only [q11EdgeS005G026082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12024871787 : Int) * (-12024871787 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (144597541493788573369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G026082P03AtanDown * q11EdgeS005G026082P03AtanDown) = N3.frac (144597541493788573369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P03AtanDown ^ 2) = (q11EdgeS005G026082P03AtanDown * q11EdgeS005G026082P03AtanDown) := pow_two q11EdgeS005G026082P03AtanDown
  have hBridge8 : (q11EdgeS005G026082P03AtanDown ^ 2) = N3.frac (144597541493788573369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082P03AtanDown ^ 2)) = N3.frac (-144597541493788573369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (144597541493788573369) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082P03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G026082P03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G026082P03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G026082P03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-144597541493788573369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G026082P03AtanDown ^ 2)) * q11EdgeS005G026082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G026082P03AtanDown ^ 2)) * q11EdgeS005G026082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G026082P03AtanDown ^ 2)) * q11EdgeS005G026082P03AtanH6)) = q11EdgeS005G026082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G026082P03AtanDown ^ 2) 5 0 q11EdgeS005G026082P03AtanH6 q11EdgeS005G026082P03AtanH5 q11EdgeS005G026082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_fc2d476a53475b75 : q11EdgeS005G026082P03AtanH4 = N3.frac (3323244626066786133281663) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G026082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P03AtanH4_exact : hsum (-q11EdgeS005G026082P03AtanDown ^ 2) 4 2 = q11EdgeS005G026082P03AtanH4 := by
  have hBridge1 : q11EdgeS005G026082P03AtanDown = N3.frac (-12024871787) (549755813888) := by simp only [q11EdgeS005G026082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12024871787 : Int) * (-12024871787 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (144597541493788573369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G026082P03AtanDown * q11EdgeS005G026082P03AtanDown) = N3.frac (144597541493788573369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P03AtanDown ^ 2) = (q11EdgeS005G026082P03AtanDown * q11EdgeS005G026082P03AtanDown) := pow_two q11EdgeS005G026082P03AtanDown
  have hBridge8 : (q11EdgeS005G026082P03AtanDown ^ 2) = N3.frac (144597541493788573369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082P03AtanDown ^ 2)) = N3.frac (-144597541493788573369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (144597541493788573369) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082P03AtanH4 = N3.frac (3323244626066786133281663) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_fc2d476a53475b75
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G026082P03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G026082P03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-144597541493788573369 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-144597541493788573369 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G026082P03AtanDown ^ 2)) * q11EdgeS005G026082P03AtanH5) = N3.frac (-144597541493788573369) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-144597541493788573369 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3323244626066786133281663 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G026082P03AtanDown ^ 2)) * q11EdgeS005G026082P03AtanH5)) = N3.frac (3323244626066786133281663) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3323244626066786133281663 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3323244626066786133281663 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G026082P03AtanDown ^ 2)) * q11EdgeS005G026082P03AtanH5)) = q11EdgeS005G026082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G026082P03AtanDown ^ 2) 4 1 q11EdgeS005G026082P03AtanH5 q11EdgeS005G026082P03AtanH4 q11EdgeS005G026082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5beefd5cb9f8db53 : q11EdgeS005G026082P03AtanH3 = N3.frac (9039677649965979892388749915959390513279957781135) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G026082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P03AtanH3_exact : hsum (-q11EdgeS005G026082P03AtanDown ^ 2) 3 3 = q11EdgeS005G026082P03AtanH3 := by
  have hBridge1 : q11EdgeS005G026082P03AtanDown = N3.frac (-12024871787) (549755813888) := by simp only [q11EdgeS005G026082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12024871787 : Int) * (-12024871787 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (144597541493788573369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G026082P03AtanDown * q11EdgeS005G026082P03AtanDown) = N3.frac (144597541493788573369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P03AtanDown ^ 2) = (q11EdgeS005G026082P03AtanDown * q11EdgeS005G026082P03AtanDown) := pow_two q11EdgeS005G026082P03AtanDown
  have hBridge8 : (q11EdgeS005G026082P03AtanDown ^ 2) = N3.frac (144597541493788573369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082P03AtanDown ^ 2)) = N3.frac (-144597541493788573369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (144597541493788573369) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082P03AtanH3 = N3.frac (9039677649965979892388749915959390513279957781135) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5beefd5cb9f8db53
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G026082P03AtanH4 = N3.frac (3323244626066786133281663) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_fc2d476a53475b75
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-144597541493788573369 : Int) * (3323244626066786133281663 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-480533002711701999507140924658667263017832647 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G026082P03AtanDown ^ 2)) * q11EdgeS005G026082P03AtanH4) = N3.frac (-480533002711701999507140924658667263017832647) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-480533002711701999507140924658667263017832647 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9039677649965979892388749915959390513279957781135 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G026082P03AtanDown ^ 2)) * q11EdgeS005G026082P03AtanH4)) = N3.frac (9039677649965979892388749915959390513279957781135) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9039677649965979892388749915959390513279957781135 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9039677649965979892388749915959390513279957781135 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G026082P03AtanDown ^ 2)) * q11EdgeS005G026082P03AtanH4)) = q11EdgeS005G026082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G026082P03AtanDown ^ 2) 3 2 q11EdgeS005G026082P03AtanH4 q11EdgeS005G026082P03AtanH3 q11EdgeS005G026082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f0bdedb5d56f0a23 : q11EdgeS005G026082P03AtanH2 = N3.frac (19125105297483035673986207282150122226761344491725175529957106136413679437) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G026082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P03AtanH2_exact : hsum (-q11EdgeS005G026082P03AtanDown ^ 2) 2 4 = q11EdgeS005G026082P03AtanH2 := by
  have hBridge1 : q11EdgeS005G026082P03AtanDown = N3.frac (-12024871787) (549755813888) := by simp only [q11EdgeS005G026082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12024871787 : Int) * (-12024871787 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (144597541493788573369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G026082P03AtanDown * q11EdgeS005G026082P03AtanDown) = N3.frac (144597541493788573369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P03AtanDown ^ 2) = (q11EdgeS005G026082P03AtanDown * q11EdgeS005G026082P03AtanDown) := pow_two q11EdgeS005G026082P03AtanDown
  have hBridge8 : (q11EdgeS005G026082P03AtanDown ^ 2) = N3.frac (144597541493788573369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082P03AtanDown ^ 2)) = N3.frac (-144597541493788573369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (144597541493788573369) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082P03AtanH2 = N3.frac (19125105297483035673986207282150122226761344491725175529957106136413679437) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f0bdedb5d56f0a23
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G026082P03AtanH3 = N3.frac (9039677649965979892388749915959390513279957781135) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5beefd5cb9f8db53
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-144597541493788573369 : Int) * (9039677649965979892388749915959390513279957781135 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-1307115164081428956587193616358465486625915826227200190682202391593815 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G026082P03AtanDown ^ 2)) * q11EdgeS005G026082P03AtanH3) = N3.frac (-1307115164081428956587193616358465486625915826227200190682202391593815) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-1307115164081428956587193616358465486625915826227200190682202391593815 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19125105297483035673986207282150122226761344491725175529957106136413679437 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G026082P03AtanDown ^ 2)) * q11EdgeS005G026082P03AtanH3)) = N3.frac (19125105297483035673986207282150122226761344491725175529957106136413679437) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19125105297483035673986207282150122226761344491725175529957106136413679437 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19125105297483035673986207282150122226761344491725175529957106136413679437 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G026082P03AtanDown ^ 2)) * q11EdgeS005G026082P03AtanH3)) = q11EdgeS005G026082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G026082P03AtanDown ^ 2) 2 3 q11EdgeS005G026082P03AtanH3 q11EdgeS005G026082P03AtanH2 q11EdgeS005G026082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ce2154435bcb1c76 : q11EdgeS005G026082P03AtanH1 = N3.frac (9634207316514467656897614602609306771009095631705705672370273638808295346858158465860698657057627) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G026082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P03AtanH1_exact : hsum (-q11EdgeS005G026082P03AtanDown ^ 2) 1 5 = q11EdgeS005G026082P03AtanH1 := by
  have hBridge1 : q11EdgeS005G026082P03AtanDown = N3.frac (-12024871787) (549755813888) := by simp only [q11EdgeS005G026082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12024871787 : Int) * (-12024871787 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (144597541493788573369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G026082P03AtanDown * q11EdgeS005G026082P03AtanDown) = N3.frac (144597541493788573369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P03AtanDown ^ 2) = (q11EdgeS005G026082P03AtanDown * q11EdgeS005G026082P03AtanDown) := pow_two q11EdgeS005G026082P03AtanDown
  have hBridge8 : (q11EdgeS005G026082P03AtanDown ^ 2) = N3.frac (144597541493788573369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082P03AtanDown ^ 2)) = N3.frac (-144597541493788573369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (144597541493788573369) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082P03AtanH1 = N3.frac (9634207316514467656897614602609306771009095631705705672370273638808295346858158465860698657057627) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ce2154435bcb1c76
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G026082P03AtanH2 = N3.frac (19125105297483035673986207282150122226761344491725175529957106136413679437) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f0bdedb5d56f0a23
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-144597541493788573369 : Int) * (19125105297483035673986207282150122226761344491725175529957106136413679437 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-2765443206825878908049735772852183546075162520598817039230490233360056566215890688212321113253 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G026082P03AtanDown ^ 2)) * q11EdgeS005G026082P03AtanH2) = N3.frac (-2765443206825878908049735772852183546075162520598817039230490233360056566215890688212321113253) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-2765443206825878908049735772852183546075162520598817039230490233360056566215890688212321113253 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9634207316514467656897614602609306771009095631705705672370273638808295346858158465860698657057627 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G026082P03AtanDown ^ 2)) * q11EdgeS005G026082P03AtanH2)) = N3.frac (9634207316514467656897614602609306771009095631705705672370273638808295346858158465860698657057627) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9634207316514467656897614602609306771009095631705705672370273638808295346858158465860698657057627 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9634207316514467656897614602609306771009095631705705672370273638808295346858158465860698657057627 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G026082P03AtanDown ^ 2)) * q11EdgeS005G026082P03AtanH2)) = q11EdgeS005G026082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G026082P03AtanDown ^ 2) 1 4 q11EdgeS005G026082P03AtanH2 q11EdgeS005G026082P03AtanH1 q11EdgeS005G026082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_36166cfd93f9463b : q11EdgeS005G026082P03AtanH0 = N3.frac (8736395811420230247914525645029596834184558783846100313107816201867845330028832696844668004123670473265228516310888980797) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G026082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P03AtanH0_exact : hsum (-q11EdgeS005G026082P03AtanDown ^ 2) 0 6 = q11EdgeS005G026082P03AtanH0 := by
  have hBridge1 : q11EdgeS005G026082P03AtanDown = N3.frac (-12024871787) (549755813888) := by simp only [q11EdgeS005G026082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12024871787 : Int) * (-12024871787 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (144597541493788573369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G026082P03AtanDown * q11EdgeS005G026082P03AtanDown) = N3.frac (144597541493788573369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P03AtanDown ^ 2) = (q11EdgeS005G026082P03AtanDown * q11EdgeS005G026082P03AtanDown) := pow_two q11EdgeS005G026082P03AtanDown
  have hBridge8 : (q11EdgeS005G026082P03AtanDown ^ 2) = N3.frac (144597541493788573369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082P03AtanDown ^ 2)) = N3.frac (-144597541493788573369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (144597541493788573369) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082P03AtanH0 = N3.frac (8736395811420230247914525645029596834184558783846100313107816201867845330028832696844668004123670473265228516310888980797) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_36166cfd93f9463b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G026082P03AtanH1 = N3.frac (9634207316514467656897614602609306771009095631705705672370273638808295346858158465860698657057627) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ce2154435bcb1c76
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-144597541493788573369 : Int) * (9634207316514467656897614602609306771009095631705705672370273638808295346858158465860698657057627 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-1393082692209462200474287578250963229924196772317139976397343457685930018388728342559680559608419240049306819550535363 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G026082P03AtanDown ^ 2)) * q11EdgeS005G026082P03AtanH1) = N3.frac (-1393082692209462200474287578250963229924196772317139976397343457685930018388728342559680559608419240049306819550535363) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-1393082692209462200474287578250963229924196772317139976397343457685930018388728342559680559608419240049306819550535363 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8736395811420230247914525645029596834184558783846100313107816201867845330028832696844668004123670473265228516310888980797 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G026082P03AtanDown ^ 2)) * q11EdgeS005G026082P03AtanH1)) = N3.frac (8736395811420230247914525645029596834184558783846100313107816201867845330028832696844668004123670473265228516310888980797) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8736395811420230247914525645029596834184558783846100313107816201867845330028832696844668004123670473265228516310888980797 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8736395811420230247914525645029596834184558783846100313107816201867845330028832696844668004123670473265228516310888980797 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G026082P03AtanDown ^ 2)) * q11EdgeS005G026082P03AtanH1)) = q11EdgeS005G026082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G026082P03AtanDown ^ 2) 0 5 q11EdgeS005G026082P03AtanH1 q11EdgeS005G026082P03AtanH0 q11EdgeS005G026082P03AtanH1_exact hBridge33
theorem q11EdgeS005G026082P03AtanP0_exact : (q11EdgeS005G026082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G026082P03AtanP0 := by
  have hBridge1 : q11EdgeS005G026082P03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G026082P03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G026082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e033d51a2d5d26ac : q11EdgeS005G026082P03AtanP1 = N3.frac (144597541493788573369) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G026082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P03AtanP1_exact : (q11EdgeS005G026082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G026082P03AtanP1 := by
  have hBridge1 : q11EdgeS005G026082P03AtanP1 = N3.frac (144597541493788573369) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e033d51a2d5d26ac
  have hBridge2 : q11EdgeS005G026082P03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G026082P03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082P03AtanDown = N3.frac (-12024871787) (549755813888) := by simp only [q11EdgeS005G026082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12024871787 : Int) * (-12024871787 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (144597541493788573369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G026082P03AtanDown * q11EdgeS005G026082P03AtanDown) = N3.frac (144597541493788573369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P03AtanDown ^ 2) = (q11EdgeS005G026082P03AtanDown * q11EdgeS005G026082P03AtanDown) := pow_two q11EdgeS005G026082P03AtanDown
  have hBridge10 : (q11EdgeS005G026082P03AtanDown ^ 2) = N3.frac (144597541493788573369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (144597541493788573369 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (144597541493788573369 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G026082P03AtanP0 * (q11EdgeS005G026082P03AtanDown ^ 2)) = N3.frac (144597541493788573369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (144597541493788573369 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (144597541493788573369 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082P03AtanP0 * (q11EdgeS005G026082P03AtanDown ^ 2)) = q11EdgeS005G026082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P03AtanDown ^ 2) 0 q11EdgeS005G026082P03AtanP0 q11EdgeS005G026082P03AtanP1 q11EdgeS005G026082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b9c929e32adfd0ee : q11EdgeS005G026082P03AtanP2 = N3.frac (20908449006047908209938126447792296010161) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G026082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P03AtanP2_exact : (q11EdgeS005G026082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G026082P03AtanP2 := by
  have hBridge1 : q11EdgeS005G026082P03AtanP2 = N3.frac (20908449006047908209938126447792296010161) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b9c929e32adfd0ee
  have hBridge2 : q11EdgeS005G026082P03AtanP1 = N3.frac (144597541493788573369) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e033d51a2d5d26ac
  have hBridge3 : q11EdgeS005G026082P03AtanDown = N3.frac (-12024871787) (549755813888) := by simp only [q11EdgeS005G026082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12024871787 : Int) * (-12024871787 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (144597541493788573369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G026082P03AtanDown * q11EdgeS005G026082P03AtanDown) = N3.frac (144597541493788573369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P03AtanDown ^ 2) = (q11EdgeS005G026082P03AtanDown * q11EdgeS005G026082P03AtanDown) := pow_two q11EdgeS005G026082P03AtanDown
  have hBridge10 : (q11EdgeS005G026082P03AtanDown ^ 2) = N3.frac (144597541493788573369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (144597541493788573369 : Int) * (144597541493788573369 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (20908449006047908209938126447792296010161 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G026082P03AtanP1 * (q11EdgeS005G026082P03AtanDown ^ 2)) = N3.frac (20908449006047908209938126447792296010161) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20908449006047908209938126447792296010161 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (20908449006047908209938126447792296010161 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082P03AtanP1 * (q11EdgeS005G026082P03AtanDown ^ 2)) = q11EdgeS005G026082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P03AtanDown ^ 2) 1 q11EdgeS005G026082P03AtanP1 q11EdgeS005G026082P03AtanP2 q11EdgeS005G026082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3cfdf42be6987220 : q11EdgeS005G026082P03AtanP3 = N3.frac (3023310322722774861405647494349840888229477120587350918002409) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G026082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P03AtanP3_exact : (q11EdgeS005G026082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G026082P03AtanP3 := by
  have hBridge1 : q11EdgeS005G026082P03AtanP3 = N3.frac (3023310322722774861405647494349840888229477120587350918002409) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3cfdf42be6987220
  have hBridge2 : q11EdgeS005G026082P03AtanP2 = N3.frac (20908449006047908209938126447792296010161) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b9c929e32adfd0ee
  have hBridge3 : q11EdgeS005G026082P03AtanDown = N3.frac (-12024871787) (549755813888) := by simp only [q11EdgeS005G026082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12024871787 : Int) * (-12024871787 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (144597541493788573369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G026082P03AtanDown * q11EdgeS005G026082P03AtanDown) = N3.frac (144597541493788573369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P03AtanDown ^ 2) = (q11EdgeS005G026082P03AtanDown * q11EdgeS005G026082P03AtanDown) := pow_two q11EdgeS005G026082P03AtanDown
  have hBridge10 : (q11EdgeS005G026082P03AtanDown ^ 2) = N3.frac (144597541493788573369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20908449006047908209938126447792296010161 : Int) * (144597541493788573369 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (3023310322722774861405647494349840888229477120587350918002409 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G026082P03AtanP2 * (q11EdgeS005G026082P03AtanDown ^ 2)) = N3.frac (3023310322722774861405647494349840888229477120587350918002409) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3023310322722774861405647494349840888229477120587350918002409 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (3023310322722774861405647494349840888229477120587350918002409 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082P03AtanP2 * (q11EdgeS005G026082P03AtanDown ^ 2)) = q11EdgeS005G026082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P03AtanDown ^ 2) 2 q11EdgeS005G026082P03AtanP2 q11EdgeS005G026082P03AtanP3 q11EdgeS005G026082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ab21a8ab74deeacf : q11EdgeS005G026082P03AtanP4 = N3.frac (437163239838505760764922413694269760413955655743668710114894962623651039415245921) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G026082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P03AtanP4_exact : (q11EdgeS005G026082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G026082P03AtanP4 := by
  have hBridge1 : q11EdgeS005G026082P03AtanP4 = N3.frac (437163239838505760764922413694269760413955655743668710114894962623651039415245921) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ab21a8ab74deeacf
  have hBridge2 : q11EdgeS005G026082P03AtanP3 = N3.frac (3023310322722774861405647494349840888229477120587350918002409) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3cfdf42be6987220
  have hBridge3 : q11EdgeS005G026082P03AtanDown = N3.frac (-12024871787) (549755813888) := by simp only [q11EdgeS005G026082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12024871787 : Int) * (-12024871787 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (144597541493788573369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G026082P03AtanDown * q11EdgeS005G026082P03AtanDown) = N3.frac (144597541493788573369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P03AtanDown ^ 2) = (q11EdgeS005G026082P03AtanDown * q11EdgeS005G026082P03AtanDown) := pow_two q11EdgeS005G026082P03AtanDown
  have hBridge10 : (q11EdgeS005G026082P03AtanDown ^ 2) = N3.frac (144597541493788573369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3023310322722774861405647494349840888229477120587350918002409 : Int) * (144597541493788573369 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (437163239838505760764922413694269760413955655743668710114894962623651039415245921 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G026082P03AtanP3 * (q11EdgeS005G026082P03AtanDown ^ 2)) = N3.frac (437163239838505760764922413694269760413955655743668710114894962623651039415245921) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (437163239838505760764922413694269760413955655743668710114894962623651039415245921 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (437163239838505760764922413694269760413955655743668710114894962623651039415245921 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082P03AtanP3 * (q11EdgeS005G026082P03AtanDown ^ 2)) = q11EdgeS005G026082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P03AtanDown ^ 2) 3 q11EdgeS005G026082P03AtanP3 q11EdgeS005G026082P03AtanP4 q11EdgeS005G026082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b088b615a55faafa : q11EdgeS005G026082P03AtanP5 = N3.frac (63212729712107382650167805636775185982582623828621615928950702190465252412755862097828532318886477849) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G026082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P03AtanP5_exact : (q11EdgeS005G026082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G026082P03AtanP5 := by
  have hBridge1 : q11EdgeS005G026082P03AtanP5 = N3.frac (63212729712107382650167805636775185982582623828621615928950702190465252412755862097828532318886477849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b088b615a55faafa
  have hBridge2 : q11EdgeS005G026082P03AtanP4 = N3.frac (437163239838505760764922413694269760413955655743668710114894962623651039415245921) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ab21a8ab74deeacf
  have hBridge3 : q11EdgeS005G026082P03AtanDown = N3.frac (-12024871787) (549755813888) := by simp only [q11EdgeS005G026082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12024871787 : Int) * (-12024871787 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (144597541493788573369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G026082P03AtanDown * q11EdgeS005G026082P03AtanDown) = N3.frac (144597541493788573369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P03AtanDown ^ 2) = (q11EdgeS005G026082P03AtanDown * q11EdgeS005G026082P03AtanDown) := pow_two q11EdgeS005G026082P03AtanDown
  have hBridge10 : (q11EdgeS005G026082P03AtanDown ^ 2) = N3.frac (144597541493788573369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (437163239838505760764922413694269760413955655743668710114894962623651039415245921 : Int) * (144597541493788573369 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (63212729712107382650167805636775185982582623828621615928950702190465252412755862097828532318886477849 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G026082P03AtanP4 * (q11EdgeS005G026082P03AtanDown ^ 2)) = N3.frac (63212729712107382650167805636775185982582623828621615928950702190465252412755862097828532318886477849) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (63212729712107382650167805636775185982582623828621615928950702190465252412755862097828532318886477849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (63212729712107382650167805636775185982582623828621615928950702190465252412755862097828532318886477849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082P03AtanP4 * (q11EdgeS005G026082P03AtanDown ^ 2)) = q11EdgeS005G026082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P03AtanDown ^ 2) 4 q11EdgeS005G026082P03AtanP4 q11EdgeS005G026082P03AtanP5 q11EdgeS005G026082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_02cc51f2882aa1fe : q11EdgeS005G026082P03AtanP6 = N3.frac (9140405307482089082462030497802574216735611923065811385276554726236602044589434995942309495928463041642432580722929803281) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G026082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P03AtanP6_exact : (q11EdgeS005G026082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G026082P03AtanP6 := by
  have hBridge1 : q11EdgeS005G026082P03AtanP6 = N3.frac (9140405307482089082462030497802574216735611923065811385276554726236602044589434995942309495928463041642432580722929803281) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_02cc51f2882aa1fe
  have hBridge2 : q11EdgeS005G026082P03AtanP5 = N3.frac (63212729712107382650167805636775185982582623828621615928950702190465252412755862097828532318886477849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b088b615a55faafa
  have hBridge3 : q11EdgeS005G026082P03AtanDown = N3.frac (-12024871787) (549755813888) := by simp only [q11EdgeS005G026082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12024871787 : Int) * (-12024871787 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (144597541493788573369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G026082P03AtanDown * q11EdgeS005G026082P03AtanDown) = N3.frac (144597541493788573369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P03AtanDown ^ 2) = (q11EdgeS005G026082P03AtanDown * q11EdgeS005G026082P03AtanDown) := pow_two q11EdgeS005G026082P03AtanDown
  have hBridge10 : (q11EdgeS005G026082P03AtanDown ^ 2) = N3.frac (144597541493788573369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (63212729712107382650167805636775185982582623828621615928950702190465252412755862097828532318886477849 : Int) * (144597541493788573369 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (9140405307482089082462030497802574216735611923065811385276554726236602044589434995942309495928463041642432580722929803281 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G026082P03AtanP5 * (q11EdgeS005G026082P03AtanDown ^ 2)) = N3.frac (9140405307482089082462030497802574216735611923065811385276554726236602044589434995942309495928463041642432580722929803281) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9140405307482089082462030497802574216735611923065811385276554726236602044589434995942309495928463041642432580722929803281 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (9140405307482089082462030497802574216735611923065811385276554726236602044589434995942309495928463041642432580722929803281 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082P03AtanP5 * (q11EdgeS005G026082P03AtanDown ^ 2)) = q11EdgeS005G026082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P03AtanDown ^ 2) 5 q11EdgeS005G026082P03AtanP5 q11EdgeS005G026082P03AtanP6 q11EdgeS005G026082P03AtanP5_exact hBridge19
def q11EdgeS005G026082P03AtanSeries : QI := ⟨((-412758257671025517920874612109449732698189957663762527876601016646721070592035930945380610338663091341778861083003323928192035873026652472626568099221704563 : Rat) / (45045 * 2 ^ 507)), ((-412758257653860092694406881724258156516216490407349522313532559732169430408558861860261667506309862048254046477044262038158458638786394815789583586818814093 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS005G026082P03AtanShifted : QI := ⟨((1118890226319121665870510534142051932648801532810373939165730658428568746194226820962235688831025742690232082465975183683492076508775784833818719515257983996008985095399677 : Rat) / (4295825958251953125 * 2 ^ 507)), ((1118890226320758688389177880621141177026931560188722642898312091053189651252523811463985958456719201786672262097541047010820555669286380004017073187429089822754128937260803 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G026082P03AtanPositive : QI := ⟨((1118890226319121665870510534142051932648801532810373939165730658428568746194226820962235688831025742690232082465975183683492076508775784833818719515257983996008985095399677 : Rat) / (4295825958251953125 * 2 ^ 507)), ((1118890226320758688389177880621141177026931560188722642898312091053189651252523811463985958456719201786672262097541047010820555669286380004017073187429089822754128937260803 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G026082P03AtanValue : QI := ⟨((-341745521165 : Rat) / 549755813888), ((-85436380291 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_37723af7e0cee19e : q11EdgeS005G026082P03AtanSeries.lo = N3.frac (-412758257671025517920874612109449732698189957663762527876601016646721070592035930945380610338663091341778861083003323928192035873026652472626568099221704563) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G026082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f6502fe09cc355d8 : q11EdgeS005G026082P03AtanSeries.hi = N3.frac (-412758257653860092694406881724258156516216490407349522313532559732169430408558861860261667506309862048254046477044262038158458638786394815789583586818814093) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G026082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P03AtanSeries_exact : atser q11EdgeS005G026082P03AtanRatio = q11EdgeS005G026082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G026082P03AtanRatio q11EdgeS005G026082P03AtanDown q11EdgeS005G026082P03AtanUp q11EdgeS005G026082P03AtanH0 q11EdgeS005G026082P03AtanP6 q11EdgeS005G026082P03AtanSeries
    q11EdgeS005G026082P03AtanDown_exact q11EdgeS005G026082P03AtanUp_exact q11EdgeS005G026082P03AtanH0_exact q11EdgeS005G026082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G026082P03AtanDown = N3.frac (-12024871787) (549755813888) := by simp only [q11EdgeS005G026082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G026082P03AtanUp = N3.frac (-24049743573) (1099511627776) := by simp only [q11EdgeS005G026082P03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G026082P03AtanH0 = N3.frac (8736395811420230247914525645029596834184558783846100313107816201867845330028832696844668004123670473265228516310888980797) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_36166cfd93f9463b
  have hBridge7 : q11EdgeS005G026082P03AtanP6 = N3.frac (9140405307482089082462030497802574216735611923065811385276554726236602044589434995942309495928463041642432580722929803281) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_02cc51f2882aa1fe
  have hInt8 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-12024871787 : Int) * 1 < (0 : Int) * 549755813888 := by decide +kernel
  have hBridge11 : q11EdgeS005G026082P03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-12024871787 : Int) * (8736395811420230247914525645029596834184558783846100313107816201867845330028832696844668004123670473265228516310888980797 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (-105054039512812099109191395016404375751370418070914003005062045335022150011543414192830572204168324732851984153894678226075030074239 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G026082P03AtanDown * q11EdgeS005G026082P03AtanH0) = N3.frac (-105054039512812099109191395016404375751370418070914003005062045335022150011543414192830572204168324732851984153894678226075030074239) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G026082P03AtanDown) = N3.frac (12024871787) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-12024871787) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (12024871787 : Int) * (9140405307482089082462030497802574216735611923065811385276554726236602044589434995942309495928463041642432580722929803281 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (109912201903686433015518387031759740194797683051854889871075430120084024612730012880977136937212366599718293681984758655455156933147 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G026082P03AtanDown) * q11EdgeS005G026082P03AtanP6) = N3.frac (109912201903686433015518387031759740194797683051854889871075430120084024612730012880977136937212366599718293681984758655455156933147) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (109912201903686433015518387031759740194797683051854889871075430120084024612730012880977136937212366599718293681984758655455156933147 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (109912201903686433015518387031759740194797683051854889871075430120084024612730012880977136937212366599718293681984758655455156933147 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G026082P03AtanDown) * q11EdgeS005G026082P03AtanP6) / (13 : Rat)) = N3.frac (109912201903686433015518387031759740194797683051854889871075430120084024612730012880977136937212366599718293681984758655455156933147) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-105054039512812099109191395016404375751370418070914003005062045335022150011543414192830572204168324732851984153894678226075030074239 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (109912201903686433015518387031759740194797683051854889871075430120084024612730012880977136937212366599718293681984758655455156933147 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-412758257671025517920874612109449732698189957663762527876601016646721070592035930945380610338663091341778861083003323928192035873026652472626568099221704563 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G026082P03AtanDown * q11EdgeS005G026082P03AtanH0) - (((-q11EdgeS005G026082P03AtanDown) * q11EdgeS005G026082P03AtanP6) / (13 : Rat))) = N3.frac (-412758257671025517920874612109449732698189957663762527876601016646721070592035930945380610338663091341778861083003323928192035873026652472626568099221704563) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-105054039512812099109191395016404375751370418070914003005062045335022150011543414192830572204168324732851984153894678226075030074239 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (109912201903686433015518387031759740194797683051854889871075430120084024612730012880977136937212366599718293681984758655455156933147 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-412758257671025517920112920550257185717392415241632432877051068703171716205229378214648428048096872352513689524028442227655988097810498095144263861674995853 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G026082P03AtanDown * q11EdgeS005G026082P03AtanH0) + (((-q11EdgeS005G026082P03AtanDown) * q11EdgeS005G026082P03AtanP6) / (13 : Rat))) = N3.frac (-412758257671025517920112920550257185717392415241632432877051068703171716205229378214648428048096872352513689524028442227655988097810498095144263861674995853) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-24049743573 : Int) * 549755813888 - (-12024871787 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge44 : (q11EdgeS005G026082P03AtanUp - q11EdgeS005G026082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-412758257671025517920112920550257185717392415241632432877051068703171716205229378214648428048096872352513689524028442227655988097810498095144263861674995853 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-412758257653860092694406881724258156516216490407349522313532559732169430408558861860261667506309862048254046477044262038158458638786394815789583586818814093 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G026082P03AtanDown * q11EdgeS005G026082P03AtanH0) + (((-q11EdgeS005G026082P03AtanDown) * q11EdgeS005G026082P03AtanP6) / (13 : Rat))) + (q11EdgeS005G026082P03AtanUp - q11EdgeS005G026082P03AtanDown)) = N3.frac (-412758257653860092694406881724258156516216490407349522313532559732169430408558861860261667506309862048254046477044262038158458638786394815789583586818814093) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G026082P03AtanSeries.lo = N3.frac (-412758257671025517920874612109449732698189957663762527876601016646721070592035930945380610338663091341778861083003323928192035873026652472626568099221704563) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_37723af7e0cee19e
  have hBridge53 : q11EdgeS005G026082P03AtanSeries.hi = N3.frac (-412758257653860092694406881724258156516216490407349522313532559732169430408558861860261667506309862048254046477044262038158458638786394815789583586818814093) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f6502fe09cc355d8
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-412758257671025517920874612109449732698189957663762527876601016646721070592035930945380610338663091341778861083003323928192035873026652472626568099221704563 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-412758257671025517920874612109449732698189957663762527876601016646721070592035930945380610338663091341778861083003323928192035873026652472626568099221704563 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G026082P03AtanDown * q11EdgeS005G026082P03AtanH0) - (((-q11EdgeS005G026082P03AtanDown) * q11EdgeS005G026082P03AtanP6) / (13 : Rat))) = q11EdgeS005G026082P03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-412758257653860092694406881724258156516216490407349522313532559732169430408558861860261667506309862048254046477044262038158458638786394815789583586818814093 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-412758257653860092694406881724258156516216490407349522313532559732169430408558861860261667506309862048254046477044262038158458638786394815789583586818814093 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G026082P03AtanDown * q11EdgeS005G026082P03AtanH0) + (((-q11EdgeS005G026082P03AtanDown) * q11EdgeS005G026082P03AtanP6) / (13 : Rat))) + (q11EdgeS005G026082P03AtanUp - q11EdgeS005G026082P03AtanDown)) = q11EdgeS005G026082P03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_8551f5b91c67336c : q11EdgeS005G026082P03AtanShifted.lo = N3.frac (1118890226319121665870510534142051932648801532810373939165730658428568746194226820962235688831025742690232082465975183683492076508775784833818719515257983996008985095399677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G026082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_017c186c601fea31 : q11EdgeS005G026082P03AtanShifted.hi = N3.frac (1118890226320758688389177880621141177026931560188722642898312091053189651252523811463985958456719201786672262097541047010820555669286380004017073187429089822754128937260803) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G026082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P03AtanShifted_exact : atanS q11EdgeS005G026082P03AtanReduced = q11EdgeS005G026082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G026082P03AtanReduced q11EdgeS005G026082P03AtanRatio q11EdgeS005G026082P03AtanIndex q11EdgeS005G026082P03AtanSeries q11EdgeS005G026082P03AtanShifted
    q11EdgeS005G026082P03AtanIndex_exact q11EdgeS005G026082P03AtanRatio_exact q11EdgeS005G026082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G026082P03AtanSeries.lo = N3.frac (-412758257671025517920874612109449732698189957663762527876601016646721070592035930945380610338663091341778861083003323928192035873026652472626568099221704563) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_37723af7e0cee19e
  have hBridge9 : q11EdgeS005G026082P03AtanSeries.hi = N3.frac (-412758257653860092694406881724258156516216490407349522313532559732169430408558861860261667506309862048254046477044262038158458638786394815789583586818814093) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f6502fe09cc355d8
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-412758257671025517920874612109449732698189957663762527876601016646721070592035930945380610338663091341778861083003323928192035873026652472626568099221704563 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1118890226319121665870510534142051932648801532810373939165730658428568746194226820962235688831025742690232082465975183683492076508775784833818719515257983996008985095399677 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G026082P03AtanSeries.lo) = N3.frac (1118890226319121665870510534142051932648801532810373939165730658428568746194226820962235688831025742690232082465975183683492076508775784833818719515257983996008985095399677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-412758257653860092694406881724258156516216490407349522313532559732169430408558861860261667506309862048254046477044262038158458638786394815789583586818814093 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1118890226320758688389177880621141177026931560188722642898312091053189651252523811463985958456719201786672262097541047010820555669286380004017073187429089822754128937260803 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G026082P03AtanSeries.hi) = N3.frac (1118890226320758688389177880621141177026931560188722642898312091053189651252523811463985958456719201786672262097541047010820555669286380004017073187429089822754128937260803) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G026082P03AtanShifted.lo = N3.frac (1118890226319121665870510534142051932648801532810373939165730658428568746194226820962235688831025742690232082465975183683492076508775784833818719515257983996008985095399677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8551f5b91c67336c
  have hBridge21 : q11EdgeS005G026082P03AtanShifted.hi = N3.frac (1118890226320758688389177880621141177026931560188722642898312091053189651252523811463985958456719201786672262097541047010820555669286380004017073187429089822754128937260803) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_017c186c601fea31
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (1118890226319121665870510534142051932648801532810373939165730658428568746194226820962235688831025742690232082465975183683492076508775784833818719515257983996008985095399677 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1118890226319121665870510534142051932648801532810373939165730658428568746194226820962235688831025742690232082465975183683492076508775784833818719515257983996008985095399677 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G026082P03AtanSeries.lo) = q11EdgeS005G026082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (1118890226320758688389177880621141177026931560188722642898312091053189651252523811463985958456719201786672262097541047010820555669286380004017073187429089822754128937260803 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1118890226320758688389177880621141177026931560188722642898312091053189651252523811463985958456719201786672262097541047010820555669286380004017073187429089822754128937260803 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G026082P03AtanSeries.hi) = q11EdgeS005G026082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G026082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_c9e26f1d93243cdd : q11EdgeS005G026082P03AtanPositive.lo = N3.frac (1118890226319121665870510534142051932648801532810373939165730658428568746194226820962235688831025742690232082465975183683492076508775784833818719515257983996008985095399677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G026082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f75e0d4e85291775 : q11EdgeS005G026082P03AtanPositive.hi = N3.frac (1118890226320758688389177880621141177026931560188722642898312091053189651252523811463985958456719201786672262097541047010820555669286380004017073187429089822754128937260803) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G026082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P03AtanPositive_exact : atanP q11EdgeS005G026082P03AtanMagnitude = q11EdgeS005G026082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G026082P03AtanMagnitude q11EdgeS005G026082P03AtanReduced q11EdgeS005G026082P03AtanShifted q11EdgeS005G026082P03AtanPositive
    q11EdgeS005G026082P03AtanReduced_exact q11EdgeS005G026082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G026082P03AtanMagnitude = N3.frac (1490180489678694276009) (2080168560931250000000) := by simp only [q11EdgeS005G026082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (2080168560931250000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (1490180489678694276009 : Int) * 1 ≤ (1 : Int) * 2080168560931250000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G026082P03AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G026082P03AtanShifted.lo = N3.frac (1118890226319121665870510534142051932648801532810373939165730658428568746194226820962235688831025742690232082465975183683492076508775784833818719515257983996008985095399677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8551f5b91c67336c
  have hBridge10 : q11EdgeS005G026082P03AtanShifted.hi = N3.frac (1118890226320758688389177880621141177026931560188722642898312091053189651252523811463985958456719201786672262097541047010820555669286380004017073187429089822754128937260803) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_017c186c601fea31
  have hBridge11 : q11EdgeS005G026082P03AtanPositive.lo = N3.frac (1118890226319121665870510534142051932648801532810373939165730658428568746194226820962235688831025742690232082465975183683492076508775784833818719515257983996008985095399677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c9e26f1d93243cdd
  have hBridge12 : q11EdgeS005G026082P03AtanPositive.hi = N3.frac (1118890226320758688389177880621141177026931560188722642898312091053189651252523811463985958456719201786672262097541047010820555669286380004017073187429089822754128937260803) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f75e0d4e85291775
  have hInt13 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (1118890226319121665870510534142051932648801532810373939165730658428568746194226820962235688831025742690232082465975183683492076508775784833818719515257983996008985095399677 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1118890226319121665870510534142051932648801532810373939165730658428568746194226820962235688831025742690232082465975183683492076508775784833818719515257983996008985095399677 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G026082P03AtanShifted.lo = q11EdgeS005G026082P03AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (1118890226320758688389177880621141177026931560188722642898312091053189651252523811463985958456719201786672262097541047010820555669286380004017073187429089822754128937260803 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1118890226320758688389177880621141177026931560188722642898312091053189651252523811463985958456719201786672262097541047010820555669286380004017073187429089822754128937260803 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G026082P03AtanShifted.hi = q11EdgeS005G026082P03AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G026082P03AtanValue_exact : atanI q11EdgeS005G026082P03AtanArgument = q11EdgeS005G026082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G026082P03AtanArgument q11EdgeS005G026082P03AtanMagnitude q11EdgeS005G026082P03AtanPositive q11EdgeS005G026082P03AtanValue
    q11EdgeS005G026082P03AtanMagnitude_exact q11EdgeS005G026082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G026082P03AtanArgument = N3.frac (-1490180489678694276009) (2080168560931250000000) := by simp only [q11EdgeS005G026082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (2080168560931250000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-1490180489678694276009 : Int) * 1 < (0 : Int) * 2080168560931250000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G026082P03AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G026082P03AtanPositive.lo = N3.frac (1118890226319121665870510534142051932648801532810373939165730658428568746194226820962235688831025742690232082465975183683492076508775784833818719515257983996008985095399677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c9e26f1d93243cdd
  have hBridge10 : q11EdgeS005G026082P03AtanPositive.hi = N3.frac (1118890226320758688389177880621141177026931560188722642898312091053189651252523811463985958456719201786672262097541047010820555669286380004017073187429089822754128937260803) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f75e0d4e85291775
  have hBridge11 : (-q11EdgeS005G026082P03AtanPositive.hi) = N3.frac (-1118890226320758688389177880621141177026931560188722642898312091053189651252523811463985958456719201786672262097541047010820555669286380004017073187429089822754128937260803) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (1118890226320758688389177880621141177026931560188722642898312091053189651252523811463985958456719201786672262097541047010820555669286380004017073187429089822754128937260803) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-683491042330 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (-1118890226320758688389177880621141177026931560188722642898312091053189651252523811463985958456719201786672262097541047010820555669286380004017073187429089822754128937260803 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1083951073860792486765822556382553188695595164935449172717522032677832555129868382712200199965291758568479895488679136190816723604130668532722344935572368767389514829135872 rfl
  have hInt14 : (-1118890226320758688389177880621141177026931560188722642898312091053189651252523811463985958456719201786672262097541047010820555669286380004017073187429089822754128937260803 : Int) * 1099511627776 < ((-683491042330 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 715974218286201050035253247982671467207708557769749233560247250475125780551876799474285411714644188194968477149577008811749088421130653856037219581803631232610485170864127 rfl
  have hBridge15 : (rdn (-q11EdgeS005G026082P03AtanPositive.hi)) = N3.frac (-683491042330) 1099511627776 := root129_rdn_cert (-683491042330 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G026082P03AtanPositive.lo) = N3.frac (-1118890226319121665870510534142051932648801532810373939165730658428568746194226820962235688831025742690232082465975183683492076508775784833818719515257983996008985095399677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (1118890226319121665870510534142051932648801532810373939165730658428568746194226820962235688831025742690232082465975183683492076508775784833818719515257983996008985095399677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-683491042328 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (-1118890226319121665870510534142051932648801532810373939165730658428568746194226820962235688831025742690232082465975183683492076508775784833818719515257983996008985095399677 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1083951075919700423446744184188931790543920502180428758010756045091350420469573133718820032208371885517853861636102618403749386458224957028162419976707710235378492425371647 rfl
  have hInt19 : (-1118890226319121665870510534142051932648801532810373939165730658428568746194226820962235688831025742690232082465975183683492076508775784833818719515257983996008985095399677 : Int) * 1099511627776 ≤ (-683491042328 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 715974216227293113354331620176292865359383220524769648267013238061607915212172048467665579471564061245594511002153526598816425567036365360597144540668289764621507574628352 rfl
  have hBridge20 : (rup (-q11EdgeS005G026082P03AtanPositive.lo)) = N3.frac (-683491042328) 1099511627776 := root129_rup_cert (-683491042328 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G026082P03AtanValue.lo = N3.frac (-341745521165) (549755813888) := by simp only [q11EdgeS005G026082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G026082P03AtanValue.hi = N3.frac (-85436380291) (137438953472) := by simp only [q11EdgeS005G026082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-683491042330 : Int) * 549755813888 = (-341745521165 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G026082P03AtanPositive.hi)) = q11EdgeS005G026082P03AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-683491042328 : Int) * 137438953472 = (-85436380291 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G026082P03AtanPositive.lo)) = q11EdgeS005G026082P03AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G026082P03 : EV := ⟨⟨((152861363337 : Rat) / 1099511627776), ((152861363351 : Rat) / 1099511627776)⟩, ⟨((-314990058429 : Rat) / 2199023255552), ((-157495029191 : Rat) / 1099511627776)⟩, ⟨((-341745521165 : Rat) / 549755813888), ((-85436380291 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS005G026082P03AtU_exact : edge q11EdgeS005G026082P03U q11EdgeS005G026082Y = q11EdgeS005G026082P03 := by
  refine q11Edge082_exact q11EdgeS005G026082P03U q11EdgeS005G026082Y q11EdgeS005G026082P03LogArgument q11EdgeS005G026082P03AtanArgument q11EdgeS005G026082P03LogValue q11EdgeS005G026082P03AtanValue q11EdgeS005G026082P03
    q11EdgeS005G026082P03LogArgument_exact q11EdgeS005G026082P03AtanArgument_exact q11EdgeS005G026082P03LogValue_exact q11EdgeS005G026082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G026082P03U = N3.frac (-1490180489678694276009) (2952938583176850201250) := by simp only [q11EdgeS005G026082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (2952938583176850201250 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-1490180489678694276009 : Int) * 1 < (0 : Int) * 2952938583176850201250 := by decide +kernel
  have hBridge19 : q11EdgeS005G026082P03U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (2362350866541480161 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 2362350866541480161 ≤ (1664134848745000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G026082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G026082P03LogValue.lo = N3.frac (-314990058429) (1099511627776) := by simp only [q11EdgeS005G026082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G026082P03LogValue.hi = N3.frac (-157495029191) (549755813888) := by simp only [q11EdgeS005G026082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-314990058429 : Int) * (2199023255552 : Int) = (-314990058429 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P03LogValue.lo) = N3.frac (-314990058429) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-157495029191 : Int) * (1099511627776 : Int) = (-157495029191 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P03LogValue.hi) = N3.frac (-157495029191) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G026082P03AtanValue.lo = N3.frac (-341745521165) (549755813888) := by simp only [q11EdgeS005G026082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G026082P03AtanValue.hi = N3.frac (-85436380291) (137438953472) := by simp only [q11EdgeS005G026082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-157495029191 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1257006656967 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P03LogValue.hi) - (1 : Rat)) = N3.frac (-1257006656967) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2952938583176850201250 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (3246790308311333734056900689920000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-1490180489678694276009 : Int) * (-1257006656967 : Int) * (3246790308311333734056900689920000 : Int) = (1873166795608462539851711480804703 : Int) * 2952938583176850201250 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G026082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P03LogValue.hi) - (1 : Rat))) = N3.frac (1873166795608462539851711480804703) (3246790308311333734056900689920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (20292439426945835837855629312 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (1664134848745000000 : Int) * (-341745521165 : Int) * (20292439426945835837855629312 : Int) = (-8886103612081226112311328125 : Int) * 2362350866541480161 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G026082Y * q11EdgeS005G026082P03AtanValue.lo) = N3.frac (-8886103612081226112311328125) (20292439426945835837855629312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (3246790308311333734056900689920000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (20292439426945835837855629312 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (3246790308311333734056900689920000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((1873166795608462539851711480804703 : Int) * 20292439426945835837855629312 + (-8886103612081226112311328125 : Int) * 3246790308311333734056900689920000) * (3246790308311333734056900689920000 : Int) = (451390217675466361881898980804703 : Int) * 3246790308311333734056900689920000 * 20292439426945835837855629312 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G026082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G026082Y * q11EdgeS005G026082P03AtanValue.lo)) = N3.frac (451390217675466361881898980804703) (3246790308311333734056900689920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-314990058429 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2514013313981 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P03LogValue.lo) - (1 : Rat)) = N3.frac (-2514013313981) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2952938583176850201250 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (6493580616622667468113801379840000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-1490180489678694276009 : Int) * (-2514013313981 : Int) * (6493580616622667468113801379840000 : Int) = (3746333591286963562718321592581829 : Int) * 2952938583176850201250 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G026082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P03LogValue.lo) - (1 : Rat))) = N3.frac (3746333591286963562718321592581829) (6493580616622667468113801379840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (5073109856736458959463907328 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (1664134848745000000 : Int) * (-85436380291 : Int) * (5073109856736458959463907328 : Int) = (-2221525903013806001324921875 : Int) * 2362350866541480161 * 137438953472 := by decide +kernel
  have hBridge72 : (q11EdgeS005G026082Y * q11EdgeS005G026082P03AtanValue.hi) = N3.frac (-2221525903013806001324921875) (5073109856736458959463907328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (6493580616622667468113801379840000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (5073109856736458959463907328 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (6493580616622667468113801379840000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((3746333591286963562718321592581829 : Int) * 5073109856736458959463907328 + (-2221525903013806001324921875 : Int) * 6493580616622667468113801379840000) * (6493580616622667468113801379840000 : Int) = (902780435429291881022421592581829 : Int) * 6493580616622667468113801379840000 * 5073109856736458959463907328 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G026082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G026082Y * q11EdgeS005G026082P03AtanValue.hi)) = N3.frac (902780435429291881022421592581829) (6493580616622667468113801379840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (3246790308311333734056900689920000 : Nat) := by decide +kernel
  have hInt79 : (152861363337 : Int) * 3246790308311333734056900689920000 ≤ (451390217675466361881898980804703 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (451390217675466361881898980804703 : Int) * 1099511627776 < ((152861363337 : Int)+1) * 3246790308311333734056900689920000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G026082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G026082Y * q11EdgeS005G026082P03AtanValue.lo))) = N3.frac (152861363337) 1099511627776 := root129_rdn_cert (152861363337 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (6493580616622667468113801379840000 : Nat) := by decide +kernel
  have hInt83 : ((152861363351 : Int)-1) * 6493580616622667468113801379840000 < (902780435429291881022421592581829 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (902780435429291881022421592581829 : Int) * 1099511627776 ≤ (152861363351 : Int) * 6493580616622667468113801379840000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G026082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G026082Y * q11EdgeS005G026082P03AtanValue.hi))) = N3.frac (152861363351) 1099511627776 := root129_rup_cert (152861363351 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G026082P03.g.lo = N3.frac (152861363337) (1099511627776) := by simp only [q11EdgeS005G026082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (152861363337 : Int) * 1099511627776 = (152861363337 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G026082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G026082Y * q11EdgeS005G026082P03AtanValue.lo))) = q11EdgeS005G026082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G026082P03.g.hi = N3.frac (152861363351) (1099511627776) := by simp only [q11EdgeS005G026082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (152861363351 : Int) * 1099511627776 = (152861363351 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G026082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G026082Y * q11EdgeS005G026082P03AtanValue.hi))) = q11EdgeS005G026082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G026082P03.l.lo = N3.frac (-314990058429) (2199023255552) := by simp only [q11EdgeS005G026082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-314990058429 : Int) * 2199023255552 = (-314990058429 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P03LogValue.lo) = q11EdgeS005G026082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G026082P03.l.hi = N3.frac (-157495029191) (1099511627776) := by simp only [q11EdgeS005G026082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-157495029191 : Int) * 1099511627776 = (-157495029191 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P03LogValue.hi) = q11EdgeS005G026082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G026082P03.a.lo = N3.frac (-341745521165) (549755813888) := by simp only [q11EdgeS005G026082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-341745521165 : Int) * 549755813888 = (-341745521165 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G026082P03AtanValue.lo = q11EdgeS005G026082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G026082P03.a.hi = N3.frac (-85436380291) (137438953472) := by simp only [q11EdgeS005G026082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-85436380291 : Int) * 137438953472 = (-85436380291 : Int) * 137438953472 := by decide +kernel
  have hBridge115 : q11EdgeS005G026082P03AtanValue.hi = q11EdgeS005G026082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G026082P03_exact : edge (q11EdgeS005G026082X - pinnedEdge 3) q11EdgeS005G026082Y = q11EdgeS005G026082P03 := by
  rw [q11EdgeS005G026082P03U_exact]
  exact q11EdgeS005G026082P03AtU_exact

end Li2Lean.P0.Q11Data
end
