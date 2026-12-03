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

def q11EdgeS005G026082P04U : Rat := ((-7437191250303202204661 : Rat) / 11811754332707400805000)
def q11EdgeS005G026082P04LogArgument : Rat := ((124545433563775108768938553409411290930124921 : Rat) / 139517540416232055270338490418914648025000000)
def q11EdgeS005G026082P04AtanArgument : Rat := ((-7437191250303202204661 : Rat) / 8320674243725000000000)
theorem q11EdgeS005G026082P04U_exact : q11EdgeS005G026082X - pinnedEdge 4 = q11EdgeS005G026082P04U := by
  have hBridge1 : q11EdgeS005G026082X = N3.frac (1421624499227348399089) (11811754332707400805000) := by simp only [q11EdgeS005G026082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1421624499227348399089 : Int) * 32 - (24 : Int) * 11811754332707400805000) * (11811754332707400805000 : Int) = (-7437191250303202204661 : Int) * 11811754332707400805000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G026082X - pinnedEdge 4) = N3.frac (-7437191250303202204661) (11811754332707400805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G026082P04U = N3.frac (-7437191250303202204661) (11811754332707400805000) := by simp only [q11EdgeS005G026082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-7437191250303202204661 : Int) * 11811754332707400805000 = (-7437191250303202204661 : Int) * 11811754332707400805000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G026082X - pinnedEdge 4) = q11EdgeS005G026082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G026082P04LogArgument_exact : q11EdgeS005G026082P04U ^ 2 + q11EdgeS005G026082Y ^ 2 = q11EdgeS005G026082P04LogArgument := by
  have hBridge1 : q11EdgeS005G026082P04U = N3.frac (-7437191250303202204661) (11811754332707400805000) := by simp only [q11EdgeS005G026082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (139517540416232055270338490418914648025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-7437191250303202204661 : Int) * (-7437191250303202204661 : Int) * (139517540416232055270338490418914648025000000 : Int) = (55311813693586508067062928409411290930124921 : Int) * 11811754332707400805000 * 11811754332707400805000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082P04U * q11EdgeS005G026082P04U) = N3.frac (55311813693586508067062928409411290930124921) (139517540416232055270338490418914648025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P04U ^ 2) = (q11EdgeS005G026082P04U * q11EdgeS005G026082P04U) := pow_two q11EdgeS005G026082P04U
  have hBridge8 : (q11EdgeS005G026082P04U ^ 2) = N3.frac (55311813693586508067062928409411290930124921) (139517540416232055270338490418914648025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082Y = N3.frac (1664134848745000000) (2362350866541480161) := by simp only [q11EdgeS005G026082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5580701616649282210813539616756585921 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1664134848745000000 : Int) * (1664134848745000000 : Int) * (5580701616649282210813539616756585921 : Int) = (2769344794807544028075025000000000000 : Int) * 2362350866541480161 * 2362350866541480161 := by decide +kernel
  have hBridge14 : (q11EdgeS005G026082Y * q11EdgeS005G026082Y) = N3.frac (2769344794807544028075025000000000000) (5580701616649282210813539616756585921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G026082Y ^ 2) = (q11EdgeS005G026082Y * q11EdgeS005G026082Y) := pow_two q11EdgeS005G026082Y
  have hBridge16 : (q11EdgeS005G026082Y ^ 2) = N3.frac (2769344794807544028075025000000000000) (5580701616649282210813539616756585921) := hBridge15.trans hBridge14
  have hInt17 : (139517540416232055270338490418914648025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5580701616649282210813539616756585921 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (139517540416232055270338490418914648025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((55311813693586508067062928409411290930124921 : Int) * 5580701616649282210813539616756585921 + (2769344794807544028075025000000000000 : Int) * 139517540416232055270338490418914648025000000) * (139517540416232055270338490418914648025000000 : Int) = (124545433563775108768938553409411290930124921 : Int) * 139517540416232055270338490418914648025000000 * 5580701616649282210813539616756585921 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G026082P04U ^ 2) + (q11EdgeS005G026082Y ^ 2)) = N3.frac (124545433563775108768938553409411290930124921) (139517540416232055270338490418914648025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G026082P04LogArgument = N3.frac (124545433563775108768938553409411290930124921) (139517540416232055270338490418914648025000000) := by simp only [q11EdgeS005G026082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (139517540416232055270338490418914648025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (139517540416232055270338490418914648025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (124545433563775108768938553409411290930124921 : Int) * 139517540416232055270338490418914648025000000 = (124545433563775108768938553409411290930124921 : Int) * 139517540416232055270338490418914648025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G026082P04U ^ 2) + (q11EdgeS005G026082Y ^ 2)) = q11EdgeS005G026082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G026082P04AtanArgument_exact : q11EdgeS005G026082P04U / q11EdgeS005G026082Y = q11EdgeS005G026082P04AtanArgument := by
  have hBridge1 : q11EdgeS005G026082P04U = N3.frac (-7437191250303202204661) (11811754332707400805000) := by simp only [q11EdgeS005G026082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082Y = N3.frac (1664134848745000000) (2362350866541480161) := by simp only [q11EdgeS005G026082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1664134848745000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-7437191250303202204661 : Int) * 2362350866541480161 * (8320674243725000000000 : Int) = (-7437191250303202204661 : Int) * 11811754332707400805000 * (1664134848745000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082P04U / q11EdgeS005G026082Y) = N3.frac (-7437191250303202204661) (8320674243725000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G026082P04AtanArgument = N3.frac (-7437191250303202204661) (8320674243725000000000) := by simp only [q11EdgeS005G026082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-7437191250303202204661 : Int) * 8320674243725000000000 = (-7437191250303202204661 : Int) * 8320674243725000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G026082P04U / q11EdgeS005G026082Y) = q11EdgeS005G026082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G026082P04LogK : Int := 0
def q11EdgeS005G026082P04LogDown : Rat := ((981519255437 : Rat) / 1099511627776)
def q11EdgeS005G026082P04LogUp : Rat := ((490759627719 : Rat) / 549755813888)
def q11EdgeS005G026082P04LogY : Rat := ((-117992372339 : Rat) / 2081030883213)
theorem q11EdgeS005G026082P04LogK_exact : logRed q11EdgeS005G026082P04LogArgument = q11EdgeS005G026082P04LogK := by
  have hBridge1 : q11EdgeS005G026082P04LogArgument = N3.frac (124545433563775108768938553409411290930124921) (139517540416232055270338490418914648025000000) := by simp only [q11EdgeS005G026082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (139517540416232055270338490418914648025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (52563898744225072681911965038708861557153481 : Int) * 124545433563775108768938553409411290930124921 + (-46923086082015158086402440112267643952715540 : Int) * 139517540416232055270338490418914648025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G026082P04LogArgument.num = (124545433563775108768938553409411290930124921 : Int) ∧ q11EdgeS005G026082P04LogArgument.den = (139517540416232055270338490418914648025000000 : Nat) := N3.canonical hInt2 (52563898744225072681911965038708861557153481) (-46923086082015158086402440112267643952715540) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 124545433563775108768938553409411290930124921 := by decide +kernel
  have hInt6 : (124545433563775108768938553409411290930124921 : Nat) < 2 ^ (146 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 124545433563775108768938553409411290930124921 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 146 ≤ 139517540416232055270338490418914648025000000 := by decide +kernel
  have hInt9 : (139517540416232055270338490418914648025000000 : Nat) < 2 ^ (146 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 139517540416232055270338490418914648025000000 = 146 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (139517540416232055270338490418914648025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (139517540416232055270338490418914648025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (124545433563775108768938553409411290930124921 : Int) * 1 * (139517540416232055270338490418914648025000000 : Int) = (124545433563775108768938553409411290930124921 : Int) * 139517540416232055270338490418914648025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G026082P04LogArgument / pow2z (0 : Int)) = N3.frac (124545433563775108768938553409411290930124921) (139517540416232055270338490418914648025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (139517540416232055270338490418914648025000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (124545433563775108768938553409411290930124921 : Int) * 3 ≤ (4 : Int) * 139517540416232055270338490418914648025000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G026082P04LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (139517540416232055270338490418914648025000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 139517540416232055270338490418914648025000000 ≤ (124545433563775108768938553409411290930124921 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G026082P04LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 146 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G026082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G026082P04LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 124545433563775108768938553409411290930124921 : Int) - (Nat.log2 139517540416232055270338490418914648025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G026082P04LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G026082P04LogDown_exact : rdn (q11EdgeS005G026082P04LogArgument / pow2z q11EdgeS005G026082P04LogK) = q11EdgeS005G026082P04LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G026082P04LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G026082P04LogK]
  have hBridge8 : pow2z q11EdgeS005G026082P04LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082P04LogArgument = N3.frac (124545433563775108768938553409411290930124921) (139517540416232055270338490418914648025000000) := by simp only [q11EdgeS005G026082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (139517540416232055270338490418914648025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (139517540416232055270338490418914648025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (124545433563775108768938553409411290930124921 : Int) * 1 * (139517540416232055270338490418914648025000000 : Int) = (124545433563775108768938553409411290930124921 : Int) * 139517540416232055270338490418914648025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082P04LogArgument / pow2z q11EdgeS005G026082P04LogK) = N3.frac (124545433563775108768938553409411290930124921) (139517540416232055270338490418914648025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (139517540416232055270338490418914648025000000 : Nat) := by decide +kernel
  have hInt17 : (981519255437 : Int) * 139517540416232055270338490418914648025000000 ≤ (124545433563775108768938553409411290930124921 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (124545433563775108768938553409411290930124921 : Int) * 1099511627776 < ((981519255437 : Int)+1) * 139517540416232055270338490418914648025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G026082P04LogArgument / pow2z q11EdgeS005G026082P04LogK)) = N3.frac (981519255437) 1099511627776 := root129_rdn_cert (981519255437 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G026082P04LogDown = N3.frac (981519255437) (1099511627776) := by simp only [q11EdgeS005G026082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (981519255437 : Int) * 1099511627776 = (981519255437 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G026082P04LogArgument / pow2z q11EdgeS005G026082P04LogK)) = q11EdgeS005G026082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G026082P04LogUp_exact : rup (q11EdgeS005G026082P04LogArgument / pow2z q11EdgeS005G026082P04LogK) = q11EdgeS005G026082P04LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G026082P04LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G026082P04LogK]
  have hBridge8 : pow2z q11EdgeS005G026082P04LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082P04LogArgument = N3.frac (124545433563775108768938553409411290930124921) (139517540416232055270338490418914648025000000) := by simp only [q11EdgeS005G026082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (139517540416232055270338490418914648025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (139517540416232055270338490418914648025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (124545433563775108768938553409411290930124921 : Int) * 1 * (139517540416232055270338490418914648025000000 : Int) = (124545433563775108768938553409411290930124921 : Int) * 139517540416232055270338490418914648025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082P04LogArgument / pow2z q11EdgeS005G026082P04LogK) = N3.frac (124545433563775108768938553409411290930124921) (139517540416232055270338490418914648025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (139517540416232055270338490418914648025000000 : Nat) := by decide +kernel
  have hInt17 : ((981519255438 : Int)-1) * 139517540416232055270338490418914648025000000 < (124545433563775108768938553409411290930124921 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (124545433563775108768938553409411290930124921 : Int) * 1099511627776 ≤ (981519255438 : Int) * 139517540416232055270338490418914648025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G026082P04LogArgument / pow2z q11EdgeS005G026082P04LogK)) = N3.frac (981519255438) 1099511627776 := root129_rup_cert (981519255438 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G026082P04LogUp = N3.frac (490759627719) (549755813888) := by simp only [q11EdgeS005G026082P04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (981519255438 : Int) * 549755813888 = (490759627719 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G026082P04LogArgument / pow2z q11EdgeS005G026082P04LogK)) = q11EdgeS005G026082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G026082P04LogY_exact : logCoordinate q11EdgeS005G026082P04LogDown = q11EdgeS005G026082P04LogY := by
  have hBridge1 : q11EdgeS005G026082P04LogDown = N3.frac (981519255437) (1099511627776) := by simp only [q11EdgeS005G026082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((981519255437 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-117992372339 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G026082P04LogDown - (1 : Rat)) = N3.frac (-117992372339) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((981519255437 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2081030883213 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G026082P04LogDown + (1 : Rat)) = N3.frac (2081030883213) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2081030883213 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2081030883213 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-117992372339 : Int) * 1099511627776 * (2081030883213 : Int) = (-117992372339 : Int) * 1099511627776 * (2081030883213 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G026082P04LogDown - (1 : Rat)) / (q11EdgeS005G026082P04LogDown + (1 : Rat))) = N3.frac (-117992372339) (2081030883213) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G026082P04LogDown = ((q11EdgeS005G026082P04LogDown - (1 : Rat)) / (q11EdgeS005G026082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G026082P04LogDown = N3.frac (-117992372339) (2081030883213) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G026082P04LogY = N3.frac (-117992372339) (2081030883213) := by simp only [q11EdgeS005G026082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2081030883213 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2081030883213 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-117992372339 : Int) * 2081030883213 = (-117992372339 : Int) * 2081030883213 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G026082P04LogDown = q11EdgeS005G026082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G026082P04LogH0 : Rat := ((195699972382641748889209053145956505869886557849304610731455457283702067442532310922910430045083260122711297436381659026900516 : Rat) / 195490081727738529636552566003977112400899670002049362308982046028945845867057979558645981205776415436171221947875418595573955)
def q11EdgeS005G026082P04LogH1 : Rat := ((15075969024704775755402384558907478983779467577253992712429586415621783455110176417584657582465582841 : Rat) / 45140636395813744737559869126501031640699067596203402696079259934375158021271337261999284881080493195)
def q11EdgeS005G026082P04LogH2 : Rat := ((2089484869206814921290356856158005679308576110570597851540032258966791316256 : Rat) / 10423429343371817225564650623836431371383101681370038083891464289427020859155)
def q11EdgeS005G026082P04LogH3 : Rat := ((68940261690203054634871922228253912534135265788685 : Rat) / 481375044532338170023714469486680356287406869720799)
def q11EdgeS005G026082P04LogH4 : Rat := ((1768995729819286452156124 : Rat) / 15879194968583022432412353)
def q11EdgeS005G026082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G026082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G026082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G026082P04LogP1 : Rat := ((13922199930185212330921 : Rat) / 4330689536886278845203369)
def q11EdgeS005G026082P04LogP2 : Rat := ((193827650896049131101201269678585190012708241 : Rat) / 18754871864896292338586278031948585309898968950161)
def q11EdgeS005G026082P04LogP3 : Rat := ((2698507307772938921313104253476100057594298855480346512927515819961 : Rat) / 81221527350949225134270004861063101595193000114571725329024397060470292409)
def q11EdgeS005G026082P04LogP4 : Rat := ((37569158251880695534679553904850625923360931602599222777439402336499006267263079389314081 : Rat) / 351745218668678530422544434751956090706745981269117423605812415073053179386529900742851570501925921)
def q11EdgeS005G026082P04LogP5 : Rat := ((523045332391450613111837743198523327460189599198033193218624706901240808817731719710852923675033464161376998601 : Rat) / 1523299338138222308856253761069951525201815610405579446563496462563214383379672567989449204200855185216918612580847417627849)
def q11EdgeS005G026082P04LogP6 : Rat := ((7281941690103954903653654301796737479345361435265680461266081849111475557750467176065475616272531147630041012056458248341926166041521 : Rat) / 6596936505220993052909738272570469221336513225281784128071200262324135419097323400582297973005584436235000702442949286113083046226461010029963023281)
theorem q11EdgeS005G026082P04LogH6_exact : hsum (q11EdgeS005G026082P04LogY ^ 2) 6 0 = q11EdgeS005G026082P04LogH6 := by
  have hBridge1 : q11EdgeS005G026082P04LogY = N3.frac (-117992372339) (2081030883213) := by simp only [q11EdgeS005G026082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2081030883213 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2081030883213 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4330689536886278845203369 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-117992372339 : Int) * (-117992372339 : Int) * (4330689536886278845203369 : Int) = (13922199930185212330921 : Int) * 2081030883213 * 2081030883213 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082P04LogY * q11EdgeS005G026082P04LogY) = N3.frac (13922199930185212330921) (4330689536886278845203369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P04LogY ^ 2) = (q11EdgeS005G026082P04LogY * q11EdgeS005G026082P04LogY) := pow_two q11EdgeS005G026082P04LogY
  have hBridge8 : (q11EdgeS005G026082P04LogY ^ 2) = N3.frac (13922199930185212330921) (4330689536886278845203369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082P04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G026082P04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G026082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G026082P04LogH5_exact : hsum (q11EdgeS005G026082P04LogY ^ 2) 5 1 = q11EdgeS005G026082P04LogH5 := by
  have hBridge1 : q11EdgeS005G026082P04LogY = N3.frac (-117992372339) (2081030883213) := by simp only [q11EdgeS005G026082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2081030883213 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2081030883213 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4330689536886278845203369 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-117992372339 : Int) * (-117992372339 : Int) * (4330689536886278845203369 : Int) = (13922199930185212330921 : Int) * 2081030883213 * 2081030883213 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082P04LogY * q11EdgeS005G026082P04LogY) = N3.frac (13922199930185212330921) (4330689536886278845203369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P04LogY ^ 2) = (q11EdgeS005G026082P04LogY * q11EdgeS005G026082P04LogY) := pow_two q11EdgeS005G026082P04LogY
  have hBridge8 : (q11EdgeS005G026082P04LogY ^ 2) = N3.frac (13922199930185212330921) (4330689536886278845203369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082P04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G026082P04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G026082P04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G026082P04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4330689536886278845203369 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (13922199930185212330921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4330689536886278845203369 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G026082P04LogY ^ 2) * q11EdgeS005G026082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G026082P04LogY ^ 2) * q11EdgeS005G026082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G026082P04LogY ^ 2) * q11EdgeS005G026082P04LogH6)) = q11EdgeS005G026082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G026082P04LogY ^ 2) 5 0 q11EdgeS005G026082P04LogH6 q11EdgeS005G026082P04LogH5 q11EdgeS005G026082P04LogH6_exact hBridge32
theorem q11EdgeS005G026082P04LogH4_exact : hsum (q11EdgeS005G026082P04LogY ^ 2) 4 2 = q11EdgeS005G026082P04LogH4 := by
  have hBridge1 : q11EdgeS005G026082P04LogY = N3.frac (-117992372339) (2081030883213) := by simp only [q11EdgeS005G026082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2081030883213 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2081030883213 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4330689536886278845203369 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-117992372339 : Int) * (-117992372339 : Int) * (4330689536886278845203369 : Int) = (13922199930185212330921 : Int) * 2081030883213 * 2081030883213 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082P04LogY * q11EdgeS005G026082P04LogY) = N3.frac (13922199930185212330921) (4330689536886278845203369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P04LogY ^ 2) = (q11EdgeS005G026082P04LogY * q11EdgeS005G026082P04LogY) := pow_two q11EdgeS005G026082P04LogY
  have hBridge8 : (q11EdgeS005G026082P04LogY ^ 2) = N3.frac (13922199930185212330921) (4330689536886278845203369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082P04LogH4 = N3.frac (1768995729819286452156124) (15879194968583022432412353) := by simp only [q11EdgeS005G026082P04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G026082P04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G026082P04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4330689536886278845203369 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (47637584905749067297237059 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (13922199930185212330921 : Int) * (1 : Int) * (47637584905749067297237059 : Int) = (13922199930185212330921 : Int) * 4330689536886278845203369 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G026082P04LogY ^ 2) * q11EdgeS005G026082P04LogH5) = N3.frac (13922199930185212330921) (47637584905749067297237059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (47637584905749067297237059 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (15879194968583022432412353 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 47637584905749067297237059 + (13922199930185212330921 : Int) * 9) * (15879194968583022432412353 : Int) = (1768995729819286452156124 : Int) * 9 * 47637584905749067297237059 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G026082P04LogY ^ 2) * q11EdgeS005G026082P04LogH5)) = N3.frac (1768995729819286452156124) (15879194968583022432412353) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15879194968583022432412353 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (15879194968583022432412353 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1768995729819286452156124 : Int) * 15879194968583022432412353 = (1768995729819286452156124 : Int) * 15879194968583022432412353 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G026082P04LogY ^ 2) * q11EdgeS005G026082P04LogH5)) = q11EdgeS005G026082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G026082P04LogY ^ 2) 4 1 q11EdgeS005G026082P04LogH5 q11EdgeS005G026082P04LogH4 q11EdgeS005G026082P04LogH5_exact hBridge32
theorem q11EdgeS005G026082P04LogH3_exact : hsum (q11EdgeS005G026082P04LogY ^ 2) 3 3 = q11EdgeS005G026082P04LogH3 := by
  have hBridge1 : q11EdgeS005G026082P04LogY = N3.frac (-117992372339) (2081030883213) := by simp only [q11EdgeS005G026082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2081030883213 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2081030883213 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4330689536886278845203369 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-117992372339 : Int) * (-117992372339 : Int) * (4330689536886278845203369 : Int) = (13922199930185212330921 : Int) * 2081030883213 * 2081030883213 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082P04LogY * q11EdgeS005G026082P04LogY) = N3.frac (13922199930185212330921) (4330689536886278845203369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P04LogY ^ 2) = (q11EdgeS005G026082P04LogY * q11EdgeS005G026082P04LogY) := pow_two q11EdgeS005G026082P04LogY
  have hBridge8 : (q11EdgeS005G026082P04LogY ^ 2) = N3.frac (13922199930185212330921) (4330689536886278845203369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082P04LogH3 = N3.frac (68940261690203054634871922228253912534135265788685) (481375044532338170023714469486680356287406869720799) := by simp only [q11EdgeS005G026082P04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G026082P04LogH4 = N3.frac (1768995729819286452156124) (15879194968583022432412353) := by simp only [q11EdgeS005G026082P04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4330689536886278845203369 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (15879194968583022432412353 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (68767863504619738574816352783811479469629552817257 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (13922199930185212330921 : Int) * (1768995729819286452156124 : Int) * (68767863504619738574816352783811479469629552817257 : Int) = (24628312226188008579367063491776152072244710204 : Int) * 4330689536886278845203369 * 15879194968583022432412353 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G026082P04LogY ^ 2) * q11EdgeS005G026082P04LogH4) = N3.frac (24628312226188008579367063491776152072244710204) (68767863504619738574816352783811479469629552817257) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (68767863504619738574816352783811479469629552817257 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (481375044532338170023714469486680356287406869720799 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 68767863504619738574816352783811479469629552817257 + (24628312226188008579367063491776152072244710204 : Int) * 7) * (481375044532338170023714469486680356287406869720799 : Int) = (68940261690203054634871922228253912534135265788685 : Int) * 7 * 68767863504619738574816352783811479469629552817257 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G026082P04LogY ^ 2) * q11EdgeS005G026082P04LogH4)) = N3.frac (68940261690203054634871922228253912534135265788685) (481375044532338170023714469486680356287406869720799) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (481375044532338170023714469486680356287406869720799 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (481375044532338170023714469486680356287406869720799 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (68940261690203054634871922228253912534135265788685 : Int) * 481375044532338170023714469486680356287406869720799 = (68940261690203054634871922228253912534135265788685 : Int) * 481375044532338170023714469486680356287406869720799 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G026082P04LogY ^ 2) * q11EdgeS005G026082P04LogH4)) = q11EdgeS005G026082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G026082P04LogY ^ 2) 3 2 q11EdgeS005G026082P04LogH4 q11EdgeS005G026082P04LogH3 q11EdgeS005G026082P04LogH4_exact hBridge32
theorem q11EdgeS005G026082P04LogH2_exact : hsum (q11EdgeS005G026082P04LogY ^ 2) 2 4 = q11EdgeS005G026082P04LogH2 := by
  have hBridge1 : q11EdgeS005G026082P04LogY = N3.frac (-117992372339) (2081030883213) := by simp only [q11EdgeS005G026082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2081030883213 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2081030883213 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4330689536886278845203369 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-117992372339 : Int) * (-117992372339 : Int) * (4330689536886278845203369 : Int) = (13922199930185212330921 : Int) * 2081030883213 * 2081030883213 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082P04LogY * q11EdgeS005G026082P04LogY) = N3.frac (13922199930185212330921) (4330689536886278845203369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P04LogY ^ 2) = (q11EdgeS005G026082P04LogY * q11EdgeS005G026082P04LogY) := pow_two q11EdgeS005G026082P04LogY
  have hBridge8 : (q11EdgeS005G026082P04LogY ^ 2) = N3.frac (13922199930185212330921) (4330689536886278845203369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082P04LogH2 = N3.frac (2089484869206814921290356856158005679308576110570597851540032258966791316256) (10423429343371817225564650623836431371383101681370038083891464289427020859155) := by simp only [q11EdgeS005G026082P04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G026082P04LogH3 = N3.frac (68940261690203054634871922228253912534135265788685) (481375044532338170023714469486680356287406869720799) := by simp only [q11EdgeS005G026082P04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4330689536886278845203369 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (481375044532338170023714469486680356287406869720799 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2084685868674363445112930124767286274276620336274007616778292857885404171831 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (13922199930185212330921 : Int) * (68940261690203054634871922228253912534135265788685 : Int) * (2084685868674363445112930124767286274276620336274007616778292857885404171831 : Int) = (959800106490295235485346278143881006391154859318046952347880216277428885 : Int) * 4330689536886278845203369 * 481375044532338170023714469486680356287406869720799 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G026082P04LogY ^ 2) * q11EdgeS005G026082P04LogH3) = N3.frac (959800106490295235485346278143881006391154859318046952347880216277428885) (2084685868674363445112930124767286274276620336274007616778292857885404171831) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2084685868674363445112930124767286274276620336274007616778292857885404171831 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (10423429343371817225564650623836431371383101681370038083891464289427020859155 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2084685868674363445112930124767286274276620336274007616778292857885404171831 + (959800106490295235485346278143881006391154859318046952347880216277428885 : Int) * 5) * (10423429343371817225564650623836431371383101681370038083891464289427020859155 : Int) = (2089484869206814921290356856158005679308576110570597851540032258966791316256 : Int) * 5 * 2084685868674363445112930124767286274276620336274007616778292857885404171831 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G026082P04LogY ^ 2) * q11EdgeS005G026082P04LogH3)) = N3.frac (2089484869206814921290356856158005679308576110570597851540032258966791316256) (10423429343371817225564650623836431371383101681370038083891464289427020859155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10423429343371817225564650623836431371383101681370038083891464289427020859155 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (10423429343371817225564650623836431371383101681370038083891464289427020859155 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2089484869206814921290356856158005679308576110570597851540032258966791316256 : Int) * 10423429343371817225564650623836431371383101681370038083891464289427020859155 = (2089484869206814921290356856158005679308576110570597851540032258966791316256 : Int) * 10423429343371817225564650623836431371383101681370038083891464289427020859155 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G026082P04LogY ^ 2) * q11EdgeS005G026082P04LogH3)) = q11EdgeS005G026082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G026082P04LogY ^ 2) 2 3 q11EdgeS005G026082P04LogH3 q11EdgeS005G026082P04LogH2 q11EdgeS005G026082P04LogH3_exact hBridge32
theorem q11EdgeS005G026082P04LogH1_exact : hsum (q11EdgeS005G026082P04LogY ^ 2) 1 5 = q11EdgeS005G026082P04LogH1 := by
  have hBridge1 : q11EdgeS005G026082P04LogY = N3.frac (-117992372339) (2081030883213) := by simp only [q11EdgeS005G026082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2081030883213 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2081030883213 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4330689536886278845203369 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-117992372339 : Int) * (-117992372339 : Int) * (4330689536886278845203369 : Int) = (13922199930185212330921 : Int) * 2081030883213 * 2081030883213 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082P04LogY * q11EdgeS005G026082P04LogY) = N3.frac (13922199930185212330921) (4330689536886278845203369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P04LogY ^ 2) = (q11EdgeS005G026082P04LogY * q11EdgeS005G026082P04LogY) := pow_two q11EdgeS005G026082P04LogY
  have hBridge8 : (q11EdgeS005G026082P04LogY ^ 2) = N3.frac (13922199930185212330921) (4330689536886278845203369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082P04LogH1 = N3.frac (15075969024704775755402384558907478983779467577253992712429586415621783455110176417584657582465582841) (45140636395813744737559869126501031640699067596203402696079259934375158021271337261999284881080493195) := by simp only [q11EdgeS005G026082P04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G026082P04LogH2 = N3.frac (2089484869206814921290356856158005679308576110570597851540032258966791316256) (10423429343371817225564650623836431371383101681370038083891464289427020859155) := by simp only [q11EdgeS005G026082P04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4330689536886278845203369 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (10423429343371817225564650623836431371383101681370038083891464289427020859155 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (45140636395813744737559869126501031640699067596203402696079259934375158021271337261999284881080493195 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (13922199930185212330921 : Int) * (2089484869206814921290356856158005679308576110570597851540032258966791316256 : Int) * (45140636395813744737559869126501031640699067596203402696079259934375158021271337261999284881080493195 : Int) = (29090226100194176215761516740468436879778378519525147069833104163397448019730663584895955438751776 : Int) * 4330689536886278845203369 * 10423429343371817225564650623836431371383101681370038083891464289427020859155 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G026082P04LogY ^ 2) * q11EdgeS005G026082P04LogH2) = N3.frac (29090226100194176215761516740468436879778378519525147069833104163397448019730663584895955438751776) (45140636395813744737559869126501031640699067596203402696079259934375158021271337261999284881080493195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (45140636395813744737559869126501031640699067596203402696079259934375158021271337261999284881080493195 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (45140636395813744737559869126501031640699067596203402696079259934375158021271337261999284881080493195 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 45140636395813744737559869126501031640699067596203402696079259934375158021271337261999284881080493195 + (29090226100194176215761516740468436879778378519525147069833104163397448019730663584895955438751776 : Int) * 3) * (45140636395813744737559869126501031640699067596203402696079259934375158021271337261999284881080493195 : Int) = (15075969024704775755402384558907478983779467577253992712429586415621783455110176417584657582465582841 : Int) * 3 * 45140636395813744737559869126501031640699067596203402696079259934375158021271337261999284881080493195 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G026082P04LogY ^ 2) * q11EdgeS005G026082P04LogH2)) = N3.frac (15075969024704775755402384558907478983779467577253992712429586415621783455110176417584657582465582841) (45140636395813744737559869126501031640699067596203402696079259934375158021271337261999284881080493195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (45140636395813744737559869126501031640699067596203402696079259934375158021271337261999284881080493195 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (45140636395813744737559869126501031640699067596203402696079259934375158021271337261999284881080493195 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (15075969024704775755402384558907478983779467577253992712429586415621783455110176417584657582465582841 : Int) * 45140636395813744737559869126501031640699067596203402696079259934375158021271337261999284881080493195 = (15075969024704775755402384558907478983779467577253992712429586415621783455110176417584657582465582841 : Int) * 45140636395813744737559869126501031640699067596203402696079259934375158021271337261999284881080493195 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G026082P04LogY ^ 2) * q11EdgeS005G026082P04LogH2)) = q11EdgeS005G026082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G026082P04LogY ^ 2) 1 4 q11EdgeS005G026082P04LogH2 q11EdgeS005G026082P04LogH1 q11EdgeS005G026082P04LogH2_exact hBridge32
theorem q11EdgeS005G026082P04LogH0_exact : hsum (q11EdgeS005G026082P04LogY ^ 2) 0 6 = q11EdgeS005G026082P04LogH0 := by
  have hBridge1 : q11EdgeS005G026082P04LogY = N3.frac (-117992372339) (2081030883213) := by simp only [q11EdgeS005G026082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2081030883213 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2081030883213 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4330689536886278845203369 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-117992372339 : Int) * (-117992372339 : Int) * (4330689536886278845203369 : Int) = (13922199930185212330921 : Int) * 2081030883213 * 2081030883213 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082P04LogY * q11EdgeS005G026082P04LogY) = N3.frac (13922199930185212330921) (4330689536886278845203369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P04LogY ^ 2) = (q11EdgeS005G026082P04LogY * q11EdgeS005G026082P04LogY) := pow_two q11EdgeS005G026082P04LogY
  have hBridge8 : (q11EdgeS005G026082P04LogY ^ 2) = N3.frac (13922199930185212330921) (4330689536886278845203369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082P04LogH0 = N3.frac (195699972382641748889209053145956505869886557849304610731455457283702067442532310922910430045083260122711297436381659026900516) (195490081727738529636552566003977112400899670002049362308982046028945845867057979558645981205776415436171221947875418595573955) := by simp only [q11EdgeS005G026082P04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G026082P04LogH1 = N3.frac (15075969024704775755402384558907478983779467577253992712429586415621783455110176417584657582465582841) (45140636395813744737559869126501031640699067596203402696079259934375158021271337261999284881080493195) := by simp only [q11EdgeS005G026082P04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4330689536886278845203369 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (45140636395813744737559869126501031640699067596203402696079259934375158021271337261999284881080493195 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (195490081727738529636552566003977112400899670002049362308982046028945845867057979558645981205776415436171221947875418595573955 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (13922199930185212330921 : Int) * (15075969024704775755402384558907478983779467577253992712429586415621783455110176417584657582465582841 : Int) * (195490081727738529636552566003977112400899670002049362308982046028945845867057979558645981205776415436171221947875418595573955 : Int) = (209890654903219252656487141979393468986887847255248422473411254756221575474331364264448839306844686540075488506240431326561 : Int) * 4330689536886278845203369 * 45140636395813744737559869126501031640699067596203402696079259934375158021271337261999284881080493195 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G026082P04LogY ^ 2) * q11EdgeS005G026082P04LogH1) = N3.frac (209890654903219252656487141979393468986887847255248422473411254756221575474331364264448839306844686540075488506240431326561) (195490081727738529636552566003977112400899670002049362308982046028945845867057979558645981205776415436171221947875418595573955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (195490081727738529636552566003977112400899670002049362308982046028945845867057979558645981205776415436171221947875418595573955 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (195490081727738529636552566003977112400899670002049362308982046028945845867057979558645981205776415436171221947875418595573955 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 195490081727738529636552566003977112400899670002049362308982046028945845867057979558645981205776415436171221947875418595573955 + (209890654903219252656487141979393468986887847255248422473411254756221575474331364264448839306844686540075488506240431326561 : Int) * 1) * (195490081727738529636552566003977112400899670002049362308982046028945845867057979558645981205776415436171221947875418595573955 : Int) = (195699972382641748889209053145956505869886557849304610731455457283702067442532310922910430045083260122711297436381659026900516 : Int) * 1 * 195490081727738529636552566003977112400899670002049362308982046028945845867057979558645981205776415436171221947875418595573955 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G026082P04LogY ^ 2) * q11EdgeS005G026082P04LogH1)) = N3.frac (195699972382641748889209053145956505869886557849304610731455457283702067442532310922910430045083260122711297436381659026900516) (195490081727738529636552566003977112400899670002049362308982046028945845867057979558645981205776415436171221947875418595573955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (195490081727738529636552566003977112400899670002049362308982046028945845867057979558645981205776415436171221947875418595573955 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (195490081727738529636552566003977112400899670002049362308982046028945845867057979558645981205776415436171221947875418595573955 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (195699972382641748889209053145956505869886557849304610731455457283702067442532310922910430045083260122711297436381659026900516 : Int) * 195490081727738529636552566003977112400899670002049362308982046028945845867057979558645981205776415436171221947875418595573955 = (195699972382641748889209053145956505869886557849304610731455457283702067442532310922910430045083260122711297436381659026900516 : Int) * 195490081727738529636552566003977112400899670002049362308982046028945845867057979558645981205776415436171221947875418595573955 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G026082P04LogY ^ 2) * q11EdgeS005G026082P04LogH1)) = q11EdgeS005G026082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G026082P04LogY ^ 2) 0 5 q11EdgeS005G026082P04LogH1 q11EdgeS005G026082P04LogH0 q11EdgeS005G026082P04LogH1_exact hBridge32
theorem q11EdgeS005G026082P04LogP0_exact : (q11EdgeS005G026082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G026082P04LogP0 := by
  have hBridge1 : q11EdgeS005G026082P04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G026082P04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G026082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G026082P04LogP1_exact : (q11EdgeS005G026082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G026082P04LogP1 := by
  have hBridge1 : q11EdgeS005G026082P04LogP1 = N3.frac (13922199930185212330921) (4330689536886278845203369) := by simp only [q11EdgeS005G026082P04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082P04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G026082P04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082P04LogY = N3.frac (-117992372339) (2081030883213) := by simp only [q11EdgeS005G026082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2081030883213 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2081030883213 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4330689536886278845203369 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-117992372339 : Int) * (-117992372339 : Int) * (4330689536886278845203369 : Int) = (13922199930185212330921 : Int) * 2081030883213 * 2081030883213 := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082P04LogY * q11EdgeS005G026082P04LogY) = N3.frac (13922199930185212330921) (4330689536886278845203369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P04LogY ^ 2) = (q11EdgeS005G026082P04LogY * q11EdgeS005G026082P04LogY) := pow_two q11EdgeS005G026082P04LogY
  have hBridge10 : (q11EdgeS005G026082P04LogY ^ 2) = N3.frac (13922199930185212330921) (4330689536886278845203369) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4330689536886278845203369 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4330689536886278845203369 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (13922199930185212330921 : Int) * (4330689536886278845203369 : Int) = (13922199930185212330921 : Int) * 1 * 4330689536886278845203369 := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082P04LogP0 * (q11EdgeS005G026082P04LogY ^ 2)) = N3.frac (13922199930185212330921) (4330689536886278845203369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4330689536886278845203369 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4330689536886278845203369 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (13922199930185212330921 : Int) * 4330689536886278845203369 = (13922199930185212330921 : Int) * 4330689536886278845203369 := by decide +kernel
  have hBridge19 : (q11EdgeS005G026082P04LogP0 * (q11EdgeS005G026082P04LogY ^ 2)) = q11EdgeS005G026082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P04LogY ^ 2) 0 q11EdgeS005G026082P04LogP0 q11EdgeS005G026082P04LogP1 q11EdgeS005G026082P04LogP0_exact hBridge19
theorem q11EdgeS005G026082P04LogP2_exact : (q11EdgeS005G026082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G026082P04LogP2 := by
  have hBridge1 : q11EdgeS005G026082P04LogP2 = N3.frac (193827650896049131101201269678585190012708241) (18754871864896292338586278031948585309898968950161) := by simp only [q11EdgeS005G026082P04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082P04LogP1 = N3.frac (13922199930185212330921) (4330689536886278845203369) := by simp only [q11EdgeS005G026082P04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082P04LogY = N3.frac (-117992372339) (2081030883213) := by simp only [q11EdgeS005G026082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2081030883213 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2081030883213 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4330689536886278845203369 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-117992372339 : Int) * (-117992372339 : Int) * (4330689536886278845203369 : Int) = (13922199930185212330921 : Int) * 2081030883213 * 2081030883213 := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082P04LogY * q11EdgeS005G026082P04LogY) = N3.frac (13922199930185212330921) (4330689536886278845203369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P04LogY ^ 2) = (q11EdgeS005G026082P04LogY * q11EdgeS005G026082P04LogY) := pow_two q11EdgeS005G026082P04LogY
  have hBridge10 : (q11EdgeS005G026082P04LogY ^ 2) = N3.frac (13922199930185212330921) (4330689536886278845203369) := hBridge9.trans hBridge8
  have hInt11 : (4330689536886278845203369 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4330689536886278845203369 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (18754871864896292338586278031948585309898968950161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (13922199930185212330921 : Int) * (13922199930185212330921 : Int) * (18754871864896292338586278031948585309898968950161 : Int) = (193827650896049131101201269678585190012708241 : Int) * 4330689536886278845203369 * 4330689536886278845203369 := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082P04LogP1 * (q11EdgeS005G026082P04LogY ^ 2)) = N3.frac (193827650896049131101201269678585190012708241) (18754871864896292338586278031948585309898968950161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (18754871864896292338586278031948585309898968950161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (18754871864896292338586278031948585309898968950161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (193827650896049131101201269678585190012708241 : Int) * 18754871864896292338586278031948585309898968950161 = (193827650896049131101201269678585190012708241 : Int) * 18754871864896292338586278031948585309898968950161 := by decide +kernel
  have hBridge19 : (q11EdgeS005G026082P04LogP1 * (q11EdgeS005G026082P04LogY ^ 2)) = q11EdgeS005G026082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P04LogY ^ 2) 1 q11EdgeS005G026082P04LogP1 q11EdgeS005G026082P04LogP2 q11EdgeS005G026082P04LogP1_exact hBridge19
theorem q11EdgeS005G026082P04LogP3_exact : (q11EdgeS005G026082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G026082P04LogP3 := by
  have hBridge1 : q11EdgeS005G026082P04LogP3 = N3.frac (2698507307772938921313104253476100057594298855480346512927515819961) (81221527350949225134270004861063101595193000114571725329024397060470292409) := by simp only [q11EdgeS005G026082P04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082P04LogP2 = N3.frac (193827650896049131101201269678585190012708241) (18754871864896292338586278031948585309898968950161) := by simp only [q11EdgeS005G026082P04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082P04LogY = N3.frac (-117992372339) (2081030883213) := by simp only [q11EdgeS005G026082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2081030883213 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2081030883213 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4330689536886278845203369 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-117992372339 : Int) * (-117992372339 : Int) * (4330689536886278845203369 : Int) = (13922199930185212330921 : Int) * 2081030883213 * 2081030883213 := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082P04LogY * q11EdgeS005G026082P04LogY) = N3.frac (13922199930185212330921) (4330689536886278845203369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P04LogY ^ 2) = (q11EdgeS005G026082P04LogY * q11EdgeS005G026082P04LogY) := pow_two q11EdgeS005G026082P04LogY
  have hBridge10 : (q11EdgeS005G026082P04LogY ^ 2) = N3.frac (13922199930185212330921) (4330689536886278845203369) := hBridge9.trans hBridge8
  have hInt11 : (18754871864896292338586278031948585309898968950161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4330689536886278845203369 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (81221527350949225134270004861063101595193000114571725329024397060470292409 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (193827650896049131101201269678585190012708241 : Int) * (13922199930185212330921 : Int) * (81221527350949225134270004861063101595193000114571725329024397060470292409 : Int) = (2698507307772938921313104253476100057594298855480346512927515819961 : Int) * 18754871864896292338586278031948585309898968950161 * 4330689536886278845203369 := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082P04LogP2 * (q11EdgeS005G026082P04LogY ^ 2)) = N3.frac (2698507307772938921313104253476100057594298855480346512927515819961) (81221527350949225134270004861063101595193000114571725329024397060470292409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (81221527350949225134270004861063101595193000114571725329024397060470292409 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (81221527350949225134270004861063101595193000114571725329024397060470292409 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2698507307772938921313104253476100057594298855480346512927515819961 : Int) * 81221527350949225134270004861063101595193000114571725329024397060470292409 = (2698507307772938921313104253476100057594298855480346512927515819961 : Int) * 81221527350949225134270004861063101595193000114571725329024397060470292409 := by decide +kernel
  have hBridge19 : (q11EdgeS005G026082P04LogP2 * (q11EdgeS005G026082P04LogY ^ 2)) = q11EdgeS005G026082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P04LogY ^ 2) 2 q11EdgeS005G026082P04LogP2 q11EdgeS005G026082P04LogP3 q11EdgeS005G026082P04LogP2_exact hBridge19
theorem q11EdgeS005G026082P04LogP4_exact : (q11EdgeS005G026082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G026082P04LogP4 := by
  have hBridge1 : q11EdgeS005G026082P04LogP4 = N3.frac (37569158251880695534679553904850625923360931602599222777439402336499006267263079389314081) (351745218668678530422544434751956090706745981269117423605812415073053179386529900742851570501925921) := by simp only [q11EdgeS005G026082P04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082P04LogP3 = N3.frac (2698507307772938921313104253476100057594298855480346512927515819961) (81221527350949225134270004861063101595193000114571725329024397060470292409) := by simp only [q11EdgeS005G026082P04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082P04LogY = N3.frac (-117992372339) (2081030883213) := by simp only [q11EdgeS005G026082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2081030883213 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2081030883213 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4330689536886278845203369 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-117992372339 : Int) * (-117992372339 : Int) * (4330689536886278845203369 : Int) = (13922199930185212330921 : Int) * 2081030883213 * 2081030883213 := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082P04LogY * q11EdgeS005G026082P04LogY) = N3.frac (13922199930185212330921) (4330689536886278845203369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P04LogY ^ 2) = (q11EdgeS005G026082P04LogY * q11EdgeS005G026082P04LogY) := pow_two q11EdgeS005G026082P04LogY
  have hBridge10 : (q11EdgeS005G026082P04LogY ^ 2) = N3.frac (13922199930185212330921) (4330689536886278845203369) := hBridge9.trans hBridge8
  have hInt11 : (81221527350949225134270004861063101595193000114571725329024397060470292409 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4330689536886278845203369 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (351745218668678530422544434751956090706745981269117423605812415073053179386529900742851570501925921 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2698507307772938921313104253476100057594298855480346512927515819961 : Int) * (13922199930185212330921 : Int) * (351745218668678530422544434751956090706745981269117423605812415073053179386529900742851570501925921 : Int) = (37569158251880695534679553904850625923360931602599222777439402336499006267263079389314081 : Int) * 81221527350949225134270004861063101595193000114571725329024397060470292409 * 4330689536886278845203369 := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082P04LogP3 * (q11EdgeS005G026082P04LogY ^ 2)) = N3.frac (37569158251880695534679553904850625923360931602599222777439402336499006267263079389314081) (351745218668678530422544434751956090706745981269117423605812415073053179386529900742851570501925921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (351745218668678530422544434751956090706745981269117423605812415073053179386529900742851570501925921 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (351745218668678530422544434751956090706745981269117423605812415073053179386529900742851570501925921 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (37569158251880695534679553904850625923360931602599222777439402336499006267263079389314081 : Int) * 351745218668678530422544434751956090706745981269117423605812415073053179386529900742851570501925921 = (37569158251880695534679553904850625923360931602599222777439402336499006267263079389314081 : Int) * 351745218668678530422544434751956090706745981269117423605812415073053179386529900742851570501925921 := by decide +kernel
  have hBridge19 : (q11EdgeS005G026082P04LogP3 * (q11EdgeS005G026082P04LogY ^ 2)) = q11EdgeS005G026082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P04LogY ^ 2) 3 q11EdgeS005G026082P04LogP3 q11EdgeS005G026082P04LogP4 q11EdgeS005G026082P04LogP3_exact hBridge19
theorem q11EdgeS005G026082P04LogP5_exact : (q11EdgeS005G026082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G026082P04LogP5 := by
  have hBridge1 : q11EdgeS005G026082P04LogP5 = N3.frac (523045332391450613111837743198523327460189599198033193218624706901240808817731719710852923675033464161376998601) (1523299338138222308856253761069951525201815610405579446563496462563214383379672567989449204200855185216918612580847417627849) := by simp only [q11EdgeS005G026082P04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082P04LogP4 = N3.frac (37569158251880695534679553904850625923360931602599222777439402336499006267263079389314081) (351745218668678530422544434751956090706745981269117423605812415073053179386529900742851570501925921) := by simp only [q11EdgeS005G026082P04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082P04LogY = N3.frac (-117992372339) (2081030883213) := by simp only [q11EdgeS005G026082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2081030883213 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2081030883213 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4330689536886278845203369 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-117992372339 : Int) * (-117992372339 : Int) * (4330689536886278845203369 : Int) = (13922199930185212330921 : Int) * 2081030883213 * 2081030883213 := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082P04LogY * q11EdgeS005G026082P04LogY) = N3.frac (13922199930185212330921) (4330689536886278845203369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P04LogY ^ 2) = (q11EdgeS005G026082P04LogY * q11EdgeS005G026082P04LogY) := pow_two q11EdgeS005G026082P04LogY
  have hBridge10 : (q11EdgeS005G026082P04LogY ^ 2) = N3.frac (13922199930185212330921) (4330689536886278845203369) := hBridge9.trans hBridge8
  have hInt11 : (351745218668678530422544434751956090706745981269117423605812415073053179386529900742851570501925921 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4330689536886278845203369 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1523299338138222308856253761069951525201815610405579446563496462563214383379672567989449204200855185216918612580847417627849 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (37569158251880695534679553904850625923360931602599222777439402336499006267263079389314081 : Int) * (13922199930185212330921 : Int) * (1523299338138222308856253761069951525201815610405579446563496462563214383379672567989449204200855185216918612580847417627849 : Int) = (523045332391450613111837743198523327460189599198033193218624706901240808817731719710852923675033464161376998601 : Int) * 351745218668678530422544434751956090706745981269117423605812415073053179386529900742851570501925921 * 4330689536886278845203369 := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082P04LogP4 * (q11EdgeS005G026082P04LogY ^ 2)) = N3.frac (523045332391450613111837743198523327460189599198033193218624706901240808817731719710852923675033464161376998601) (1523299338138222308856253761069951525201815610405579446563496462563214383379672567989449204200855185216918612580847417627849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1523299338138222308856253761069951525201815610405579446563496462563214383379672567989449204200855185216918612580847417627849 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1523299338138222308856253761069951525201815610405579446563496462563214383379672567989449204200855185216918612580847417627849 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (523045332391450613111837743198523327460189599198033193218624706901240808817731719710852923675033464161376998601 : Int) * 1523299338138222308856253761069951525201815610405579446563496462563214383379672567989449204200855185216918612580847417627849 = (523045332391450613111837743198523327460189599198033193218624706901240808817731719710852923675033464161376998601 : Int) * 1523299338138222308856253761069951525201815610405579446563496462563214383379672567989449204200855185216918612580847417627849 := by decide +kernel
  have hBridge19 : (q11EdgeS005G026082P04LogP4 * (q11EdgeS005G026082P04LogY ^ 2)) = q11EdgeS005G026082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P04LogY ^ 2) 4 q11EdgeS005G026082P04LogP4 q11EdgeS005G026082P04LogP5 q11EdgeS005G026082P04LogP4_exact hBridge19
theorem q11EdgeS005G026082P04LogP6_exact : (q11EdgeS005G026082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G026082P04LogP6 := by
  have hBridge1 : q11EdgeS005G026082P04LogP6 = N3.frac (7281941690103954903653654301796737479345361435265680461266081849111475557750467176065475616272531147630041012056458248341926166041521) (6596936505220993052909738272570469221336513225281784128071200262324135419097323400582297973005584436235000702442949286113083046226461010029963023281) := by simp only [q11EdgeS005G026082P04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082P04LogP5 = N3.frac (523045332391450613111837743198523327460189599198033193218624706901240808817731719710852923675033464161376998601) (1523299338138222308856253761069951525201815610405579446563496462563214383379672567989449204200855185216918612580847417627849) := by simp only [q11EdgeS005G026082P04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082P04LogY = N3.frac (-117992372339) (2081030883213) := by simp only [q11EdgeS005G026082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2081030883213 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2081030883213 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4330689536886278845203369 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-117992372339 : Int) * (-117992372339 : Int) * (4330689536886278845203369 : Int) = (13922199930185212330921 : Int) * 2081030883213 * 2081030883213 := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082P04LogY * q11EdgeS005G026082P04LogY) = N3.frac (13922199930185212330921) (4330689536886278845203369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P04LogY ^ 2) = (q11EdgeS005G026082P04LogY * q11EdgeS005G026082P04LogY) := pow_two q11EdgeS005G026082P04LogY
  have hBridge10 : (q11EdgeS005G026082P04LogY ^ 2) = N3.frac (13922199930185212330921) (4330689536886278845203369) := hBridge9.trans hBridge8
  have hInt11 : (1523299338138222308856253761069951525201815610405579446563496462563214383379672567989449204200855185216918612580847417627849 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4330689536886278845203369 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6596936505220993052909738272570469221336513225281784128071200262324135419097323400582297973005584436235000702442949286113083046226461010029963023281 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (523045332391450613111837743198523327460189599198033193218624706901240808817731719710852923675033464161376998601 : Int) * (13922199930185212330921 : Int) * (6596936505220993052909738272570469221336513225281784128071200262324135419097323400582297973005584436235000702442949286113083046226461010029963023281 : Int) = (7281941690103954903653654301796737479345361435265680461266081849111475557750467176065475616272531147630041012056458248341926166041521 : Int) * 1523299338138222308856253761069951525201815610405579446563496462563214383379672567989449204200855185216918612580847417627849 * 4330689536886278845203369 := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082P04LogP5 * (q11EdgeS005G026082P04LogY ^ 2)) = N3.frac (7281941690103954903653654301796737479345361435265680461266081849111475557750467176065475616272531147630041012056458248341926166041521) (6596936505220993052909738272570469221336513225281784128071200262324135419097323400582297973005584436235000702442949286113083046226461010029963023281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6596936505220993052909738272570469221336513225281784128071200262324135419097323400582297973005584436235000702442949286113083046226461010029963023281 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6596936505220993052909738272570469221336513225281784128071200262324135419097323400582297973005584436235000702442949286113083046226461010029963023281 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (7281941690103954903653654301796737479345361435265680461266081849111475557750467176065475616272531147630041012056458248341926166041521 : Int) * 6596936505220993052909738272570469221336513225281784128071200262324135419097323400582297973005584436235000702442949286113083046226461010029963023281 = (7281941690103954903653654301796737479345361435265680461266081849111475557750467176065475616272531147630041012056458248341926166041521 : Int) * 6596936505220993052909738272570469221336513225281784128071200262324135419097323400582297973005584436235000702442949286113083046226461010029963023281 := by decide +kernel
  have hBridge19 : (q11EdgeS005G026082P04LogP5 * (q11EdgeS005G026082P04LogY ^ 2)) = q11EdgeS005G026082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P04LogY ^ 2) 5 q11EdgeS005G026082P04LogP5 q11EdgeS005G026082P04LogP6 q11EdgeS005G026082P04LogP5_exact hBridge19
def q11EdgeS005G026082P04LogPositive : QI := ⟨((-124816289011 : Rat) / 1099511627776), ((-124816289009 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G026082P04LogPositive_exact : logPos q11EdgeS005G026082P04LogArgument q11EdgeS005G026082P04LogK = q11EdgeS005G026082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G026082P04LogArgument q11EdgeS005G026082P04LogK q11EdgeS005G026082P04LogDown q11EdgeS005G026082P04LogUp q11EdgeS005G026082P04LogY q11EdgeS005G026082P04LogH0 q11EdgeS005G026082P04LogP6 q11EdgeS005G026082P04LogPositive
    q11EdgeS005G026082P04LogDown_exact q11EdgeS005G026082P04LogUp_exact q11EdgeS005G026082P04LogY_exact q11EdgeS005G026082P04LogH0_exact q11EdgeS005G026082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G026082P04LogDown = N3.frac (981519255437) (1099511627776) := by simp only [q11EdgeS005G026082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G026082P04LogUp = N3.frac (490759627719) (549755813888) := by simp only [q11EdgeS005G026082P04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G026082P04LogY = N3.frac (-117992372339) (2081030883213) := by simp only [q11EdgeS005G026082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G026082P04LogH0 = N3.frac (195699972382641748889209053145956505869886557849304610731455457283702067442532310922910430045083260122711297436381659026900516) (195490081727738529636552566003977112400899670002049362308982046028945845867057979558645981205776415436171221947875418595573955) := by simp only [q11EdgeS005G026082P04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G026082P04LogP6 = N3.frac (7281941690103954903653654301796737479345361435265680461266081849111475557750467176065475616272531147630041012056458248341926166041521) (6596936505220993052909738272570469221336513225281784128071200262324135419097323400582297973005584436235000702442949286113083046226461010029963023281) := by simp only [q11EdgeS005G026082P04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (981519255437 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G026082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2081030883213 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-117992372339 : Int) * 1 < (0 : Int) * 2081030883213 := by decide +kernel
  have hBridge16 : q11EdgeS005G026082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G026082P04LogY) = N3.frac (117992372339) (2081030883213) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-117992372339) (2081030883213))
  have hInt18 : (2081030883213 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (195490081727738529636552566003977112400899670002049362308982046028945845867057979558645981205776415436171221947875418595573955 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (406820897437257265330684962319757968290281615200165025965884340250576992988071032982808346199049892512540604637280632608839351626309517415 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-117992372339 : Int) * (195699972382641748889209053145956505869886557849304610731455457283702067442532310922910430045083260122711297436381659026900516 : Int) * (406820897437257265330684962319757968290281615200165025965884340250576992988071032982808346199049892512540604637280632608839351626309517415 : Int) = (-23091104008104682215381694258007339352899093821446212681655347455212083898023361915454164187426076584654942237315320876812586100983226924 : Int) * 2081030883213 * 195490081727738529636552566003977112400899670002049362308982046028945845867057979558645981205776415436171221947875418595573955 := by decide +kernel
  have hBridge22 : (q11EdgeS005G026082P04LogY * q11EdgeS005G026082P04LogH0) = N3.frac (-23091104008104682215381694258007339352899093821446212681655347455212083898023361915454164187426076584654942237315320876812586100983226924) (406820897437257265330684962319757968290281615200165025965884340250576992988071032982808346199049892512540604637280632608839351626309517415) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (406820897437257265330684962319757968290281615200165025965884340250576992988071032982808346199049892512540604637280632608839351626309517415 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (406820897437257265330684962319757968290281615200165025965884340250576992988071032982808346199049892512540604637280632608839351626309517415 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-23091104008104682215381694258007339352899093821446212681655347455212083898023361915454164187426076584654942237315320876812586100983226924 : Int) * (406820897437257265330684962319757968290281615200165025965884340250576992988071032982808346199049892512540604637280632608839351626309517415 : Int) = (-46182208016209364430763388516014678705798187642892425363310694910424167796046723830908328374852153169309884474630641753625172201966453848 : Int) * 1 * 406820897437257265330684962319757968290281615200165025965884340250576992988071032982808346199049892512540604637280632608839351626309517415 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G026082P04LogY * q11EdgeS005G026082P04LogH0)) = N3.frac (-46182208016209364430763388516014678705798187642892425363310694910424167796046723830908328374852153169309884474630641753625172201966453848) (406820897437257265330684962319757968290281615200165025965884340250576992988071032982808346199049892512540604637280632608839351626309517415) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2081030883213 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (6596936505220993052909738272570469221336513225281784128071200262324135419097323400582297973005584436235000702442949286113083046226461010029963023281 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (13728428601960124758645689876935992495459756501494006464840414988053392819290718823518072149256951011519370192228526159624477047483068662513962001932191111081853 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (117992372339 : Int) * (7281941690103954903653654301796737479345361435265680461266081849111475557750467176065475616272531147630041012056458248341926166041521 : Int) * (13728428601960124758645689876935992495459756501494006464840414988053392819290718823518072149256951011519370192228526159624477047483068662513962001932191111081853 : Int) = (859213575249632798608366849875589725358354208442399614373904796892010840327790820289515467958353982469138776516406009727968281568017883565887619 : Int) * 2081030883213 * 6596936505220993052909738272570469221336513225281784128071200262324135419097323400582297973005584436235000702442949286113083046226461010029963023281 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G026082P04LogY) * q11EdgeS005G026082P04LogP6) = N3.frac (859213575249632798608366849875589725358354208442399614373904796892010840327790820289515467958353982469138776516406009727968281568017883565887619) (13728428601960124758645689876935992495459756501494006464840414988053392819290718823518072149256951011519370192228526159624477047483068662513962001932191111081853) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2081030883213 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2081030883213 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4330689536886278845203369 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-117992372339 : Int) * (-117992372339 : Int) * (4330689536886278845203369 : Int) = (13922199930185212330921 : Int) * 2081030883213 * 2081030883213 := by decide +kernel
  have hBridge37 : (q11EdgeS005G026082P04LogY * q11EdgeS005G026082P04LogY) = N3.frac (13922199930185212330921) (4330689536886278845203369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G026082P04LogY ^ 2) = (q11EdgeS005G026082P04LogY * q11EdgeS005G026082P04LogY) := pow_two q11EdgeS005G026082P04LogY
  have hBridge39 : (q11EdgeS005G026082P04LogY ^ 2) = N3.frac (13922199930185212330921) (4330689536886278845203369) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4330689536886278845203369 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4330689536886278845203369 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4330689536886278845203369 - (13922199930185212330921 : Int) * 1) * (4330689536886278845203369 : Int) = (4316767336956093632872448 : Int) * 1 * 4330689536886278845203369 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G026082P04LogY ^ 2)) = N3.frac (4316767336956093632872448) (4330689536886278845203369) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (13728428601960124758645689876935992495459756501494006464840414988053392819290718823518072149256951011519370192228526159624477047483068662513962001932191111081853 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4330689536886278845203369 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (13684294769207666042862880154057645284959875984469645705955271467331306976779126345707827127770545081248787806582569316123393917200263382043391202720611068542976 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4316767336956093632872448 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (859213575249632798608366849875589725358354208442399614373904796892010840327790820289515467958353982469138776516406009727968281568017883565887619 : Int) * 4330689536886278845203369 * (13684294769207666042862880154057645284959875984469645705955271467331306976779126345707827127770545081248787806582569316123393917200263382043391202720611068542976 : Int) = (859213575249632798608366849875589725358354208442399614373904796892010840327790820289515467958353982469138776516406009727968281568017883565887619 : Int) * 13728428601960124758645689876935992495459756501494006464840414988053392819290718823518072149256951011519370192228526159624477047483068662513962001932191111081853 * (4316767336956093632872448 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G026082P04LogY) * q11EdgeS005G026082P04LogP6) / ((1 : Rat) - (q11EdgeS005G026082P04LogY ^ 2))) = N3.frac (859213575249632798608366849875589725358354208442399614373904796892010840327790820289515467958353982469138776516406009727968281568017883565887619) (13684294769207666042862880154057645284959875984469645705955271467331306976779126345707827127770545081248787806582569316123393917200263382043391202720611068542976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (13684294769207666042862880154057645284959875984469645705955271467331306976779126345707827127770545081248787806582569316123393917200263382043391202720611068542976 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (6842147384603833021431440077028822642479937992234822852977635733665653488389563172853913563885272540624393903291284658061696958600131691021695601360305534271488 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (859213575249632798608366849875589725358354208442399614373904796892010840327790820289515467958353982469138776516406009727968281568017883565887619 : Int) * (6842147384603833021431440077028822642479937992234822852977635733665653488389563172853913563885272540624393903291284658061696958600131691021695601360305534271488 : Int) = (859213575249632798608366849875589725358354208442399614373904796892010840327790820289515467958353982469138776516406009727968281568017883565887619 : Int) * 1 * 13684294769207666042862880154057645284959875984469645705955271467331306976779126345707827127770545081248787806582569316123393917200263382043391202720611068542976 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G026082P04LogY) * q11EdgeS005G026082P04LogP6) / ((1 : Rat) - (q11EdgeS005G026082P04LogY ^ 2)))) = N3.frac (859213575249632798608366849875589725358354208442399614373904796892010840327790820289515467958353982469138776516406009727968281568017883565887619) (6842147384603833021431440077028822642479937992234822852977635733665653488389563172853913563885272540624393903291284658061696958600131691021695601360305534271488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge61 : (q11EdgeS005G026082P04LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G026082P04LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge62 : (q11EdgeS005G026082P04LogK : Rat) = N3.frac (0) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G026082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((490759627719 : Int) * 1099511627776 - (981519255437 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G026082P04LogUp - q11EdgeS005G026082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (981519255437 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (981519255437 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (981519255437 : Int) = (1 : Int) * 1099511627776 * (981519255437 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G026082P04LogUp - q11EdgeS005G026082P04LogDown) / q11EdgeS005G026082P04LogDown) = N3.frac (1) (981519255437) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (406820897437257265330684962319757968290281615200165025965884340250576992988071032982808346199049892512540604637280632608839351626309517415 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (6842147384603833021431440077028822642479937992234822852977635733665653488389563172853913563885272540624393903291284658061696958600131691021695601360305534271488 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (376318106153210816178729204236585245336396589572915256913769965351610941861425974506965246013689989734341664681020656193393332723007243006193258074816804384931840 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-46182208016209364430763388516014678705798187642892425363310694910424167796046723830908328374852153169309884474630641753625172201966453848 : Int) * 6842147384603833021431440077028822642479937992234822852977635733665653488389563172853913563885272540624393903291284658061696958600131691021695601360305534271488 - (859213575249632798608366849875589725358354208442399614373904796892010840327790820289515467958353982469138776516406009727968281568017883565887619 : Int) * 406820897437257265330684962319757968290281615200165025965884340250576992988071032982808346199049892512540604637280632608839351626309517415) * (376318106153210816178729204236585245336396589572915256913769965351610941861425974506965246013689989734341664681020656193393332723007243006193258074816804384931840 : Int) = (-42719538667046716817102709491437284782645012729862711308092384854623793281552112010236364652804374840136841028612153951748778796257865852398677862474151408700453 : Int) * 406820897437257265330684962319757968290281615200165025965884340250576992988071032982808346199049892512540604637280632608839351626309517415 * 6842147384603833021431440077028822642479937992234822852977635733665653488389563172853913563885272540624393903291284658061696958600131691021695601360305534271488 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G026082P04LogY * q11EdgeS005G026082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G026082P04LogY) * q11EdgeS005G026082P04LogP6) / ((1 : Rat) - (q11EdgeS005G026082P04LogY ^ 2))))) = N3.frac (-42719538667046716817102709491437284782645012729862711308092384854623793281552112010236364652804374840136841028612153951748778796257865852398677862474151408700453) (376318106153210816178729204236585245336396589572915256913769965351610941861425974506965246013689989734341664681020656193393332723007243006193258074816804384931840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G026082P04LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (376318106153210816178729204236585245336396589572915256913769965351610941861425974506965246013689989734341664681020656193393332723007243006193258074816804384931840 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (376318106153210816178729204236585245336396589572915256913769965351610941861425974506965246013689989734341664681020656193393332723007243006193258074816804384931840 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-42719538667046716817102709491437284782645012729862711308092384854623793281552112010236364652804374840136841028612153951748778796257865852398677862474151408700453 : Int) * 1 + (0 : Int) * 376318106153210816178729204236585245336396589572915256913769965351610941861425974506965246013689989734341664681020656193393332723007243006193258074816804384931840) * (376318106153210816178729204236585245336396589572915256913769965351610941861425974506965246013689989734341664681020656193393332723007243006193258074816804384931840 : Int) = (-42719538667046716817102709491437284782645012729862711308092384854623793281552112010236364652804374840136841028612153951748778796257865852398677862474151408700453 : Int) * 376318106153210816178729204236585245336396589572915256913769965351610941861425974506965246013689989734341664681020656193393332723007243006193258074816804384931840 * 1 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G026082P04LogY * q11EdgeS005G026082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G026082P04LogY) * q11EdgeS005G026082P04LogP6) / ((1 : Rat) - (q11EdgeS005G026082P04LogY ^ 2))))) + ((q11EdgeS005G026082P04LogK : Rat) * L2.lo)) = N3.frac (-42719538667046716817102709491437284782645012729862711308092384854623793281552112010236364652804374840136841028612153951748778796257865852398677862474151408700453) (376318106153210816178729204236585245336396589572915256913769965351610941861425974506965246013689989734341664681020656193393332723007243006193258074816804384931840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (406820897437257265330684962319757968290281615200165025965884340250576992988071032982808346199049892512540604637280632608839351626309517415 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (6842147384603833021431440077028822642479937992234822852977635733665653488389563172853913563885272540624393903291284658061696958600131691021695601360305534271488 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (376318106153210816178729204236585245336396589572915256913769965351610941861425974506965246013689989734341664681020656193393332723007243006193258074816804384931840 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-46182208016209364430763388516014678705798187642892425363310694910424167796046723830908328374852153169309884474630641753625172201966453848 : Int) * 6842147384603833021431440077028822642479937992234822852977635733665653488389563172853913563885272540624393903291284658061696958600131691021695601360305534271488 + (859213575249632798608366849875589725358354208442399614373904796892010840327790820289515467958353982469138776516406009727968281568017883565887619 : Int) * 406820897437257265330684962319757968290281615200165025965884340250576992988071032982808346199049892512540604637280632608839351626309517415) * (376318106153210816178729204236585245336396589572915256913769965351610941861425974506965246013689989734341664681020656193393332723007243006193258074816804384931840 : Int) = (-42719538667046622303609432031829437862291526414992921889129456190666212152024453889043928595814142993435365609674082346483361991596795775887705380506959161062363 : Int) * 406820897437257265330684962319757968290281615200165025965884340250576992988071032982808346199049892512540604637280632608839351626309517415 * 6842147384603833021431440077028822642479937992234822852977635733665653488389563172853913563885272540624393903291284658061696958600131691021695601360305534271488 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G026082P04LogY * q11EdgeS005G026082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G026082P04LogY) * q11EdgeS005G026082P04LogP6) / ((1 : Rat) - (q11EdgeS005G026082P04LogY ^ 2))))) = N3.frac (-42719538667046622303609432031829437862291526414992921889129456190666212152024453889043928595814142993435365609674082346483361991596795775887705380506959161062363) (376318106153210816178729204236585245336396589572915256913769965351610941861425974506965246013689989734341664681020656193393332723007243006193258074816804384931840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (376318106153210816178729204236585245336396589572915256913769965351610941861425974506965246013689989734341664681020656193393332723007243006193258074816804384931840 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (981519255437 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (376318106153210816178729204236585245336396589572915256913769965351610941861425974506965246013689989734341664681020656193393332723007243006193258074816804384931840 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-42719538667046622303609432031829437862291526414992921889129456190666212152024453889043928595814142993435365609674082346483361991596795775887705380506959161062363 : Int) * 981519255437 + (1 : Int) * 376318106153210816178729204236585245336396589572915256913769965351610941861425974506965246013689989734341664681020656193393332723007243006193258074816804384931840) * (376318106153210816178729204236585245336396589572915256913769965351610941861425974506965246013689989734341664681020656193393332723007243006193258074816804384931840 : Int) = (-42719538666663218611762690418144331787570461578946184063063587694868862325516802678800903464706793231132660561255995471027906263813483792179652800197901158446043 : Int) * 376318106153210816178729204236585245336396589572915256913769965351610941861425974506965246013689989734341664681020656193393332723007243006193258074816804384931840 * 981519255437 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G026082P04LogY * q11EdgeS005G026082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G026082P04LogY) * q11EdgeS005G026082P04LogP6) / ((1 : Rat) - (q11EdgeS005G026082P04LogY ^ 2))))) + ((q11EdgeS005G026082P04LogUp - q11EdgeS005G026082P04LogDown) / q11EdgeS005G026082P04LogDown)) = N3.frac (-42719538666663218611762690418144331787570461578946184063063587694868862325516802678800903464706793231132660561255995471027906263813483792179652800197901158446043) (376318106153210816178729204236585245336396589572915256913769965351610941861425974506965246013689989734341664681020656193393332723007243006193258074816804384931840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G026082P04LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (376318106153210816178729204236585245336396589572915256913769965351610941861425974506965246013689989734341664681020656193393332723007243006193258074816804384931840 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (376318106153210816178729204236585245336396589572915256913769965351610941861425974506965246013689989734341664681020656193393332723007243006193258074816804384931840 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-42719538666663218611762690418144331787570461578946184063063587694868862325516802678800903464706793231132660561255995471027906263813483792179652800197901158446043 : Int) * 1 + (0 : Int) * 376318106153210816178729204236585245336396589572915256913769965351610941861425974506965246013689989734341664681020656193393332723007243006193258074816804384931840) * (376318106153210816178729204236585245336396589572915256913769965351610941861425974506965246013689989734341664681020656193393332723007243006193258074816804384931840 : Int) = (-42719538666663218611762690418144331787570461578946184063063587694868862325516802678800903464706793231132660561255995471027906263813483792179652800197901158446043 : Int) * 376318106153210816178729204236585245336396589572915256913769965351610941861425974506965246013689989734341664681020656193393332723007243006193258074816804384931840 * 1 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G026082P04LogY * q11EdgeS005G026082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G026082P04LogY) * q11EdgeS005G026082P04LogP6) / ((1 : Rat) - (q11EdgeS005G026082P04LogY ^ 2))))) + ((q11EdgeS005G026082P04LogUp - q11EdgeS005G026082P04LogDown) / q11EdgeS005G026082P04LogDown)) + ((q11EdgeS005G026082P04LogK : Rat) * L2.hi)) = N3.frac (-42719538666663218611762690418144331787570461578946184063063587694868862325516802678800903464706793231132660561255995471027906263813483792179652800197901158446043) (376318106153210816178729204236585245336396589572915256913769965351610941861425974506965246013689989734341664681020656193393332723007243006193258074816804384931840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (376318106153210816178729204236585245336396589572915256913769965351610941861425974506965246013689989734341664681020656193393332723007243006193258074816804384931840 : Nat) := by decide +kernel
  have hInt114 : (-124816289011 : Int) * 376318106153210816178729204236585245336396589572915256913769965351610941861425974506965246013689989734341664681020656193393332723007243006193258074816804384931840 ≤ (-42719538667046716817102709491437284782645012729862711308092384854623793281552112010236364652804374840136841028612153951748778796257865852398677862474151408700453 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (-42719538667046716817102709491437284782645012729862711308092384854623793281552112010236364652804374840136841028612153951748778796257865852398677862474151408700453 : Int) * 1099511627776 < ((-124816289011 : Int)+1) * 376318106153210816178729204236585245336396589572915256913769965351610941861425974506965246013689989734341664681020656193393332723007243006193258074816804384931840 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G026082P04LogY * q11EdgeS005G026082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G026082P04LogY) * q11EdgeS005G026082P04LogP6) / ((1 : Rat) - (q11EdgeS005G026082P04LogY ^ 2))))) + ((q11EdgeS005G026082P04LogK : Rat) * L2.lo))) = N3.frac (-124816289011) 1099511627776 := root129_rdn_cert (-124816289011 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (376318106153210816178729204236585245336396589572915256913769965351610941861425974506965246013689989734341664681020656193393332723007243006193258074816804384931840 : Nat) := by decide +kernel
  have hInt118 : ((-124816289009 : Int)-1) * 376318106153210816178729204236585245336396589572915256913769965351610941861425974506965246013689989734341664681020656193393332723007243006193258074816804384931840 < (-42719538666663218611762690418144331787570461578946184063063587694868862325516802678800903464706793231132660561255995471027906263813483792179652800197901158446043 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (-42719538666663218611762690418144331787570461578946184063063587694868862325516802678800903464706793231132660561255995471027906263813483792179652800197901158446043 : Int) * 1099511627776 ≤ (-124816289009 : Int) * 376318106153210816178729204236585245336396589572915256913769965351610941861425974506965246013689989734341664681020656193393332723007243006193258074816804384931840 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G026082P04LogY * q11EdgeS005G026082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G026082P04LogY) * q11EdgeS005G026082P04LogP6) / ((1 : Rat) - (q11EdgeS005G026082P04LogY ^ 2))))) + ((q11EdgeS005G026082P04LogUp - q11EdgeS005G026082P04LogDown) / q11EdgeS005G026082P04LogDown)) + ((q11EdgeS005G026082P04LogK : Rat) * L2.hi))) = N3.frac (-124816289009) 1099511627776 := root129_rup_cert (-124816289009 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G026082P04LogPositive.lo = N3.frac (-124816289011) (1099511627776) := by simp only [q11EdgeS005G026082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G026082P04LogPositive.hi = N3.frac (-124816289009) (1099511627776) := by simp only [q11EdgeS005G026082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (-124816289011 : Int) * 1099511627776 = (-124816289011 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G026082P04LogY * q11EdgeS005G026082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G026082P04LogY) * q11EdgeS005G026082P04LogP6) / ((1 : Rat) - (q11EdgeS005G026082P04LogY ^ 2))))) + ((q11EdgeS005G026082P04LogK : Rat) * L2.lo))) = q11EdgeS005G026082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (-124816289009 : Int) * 1099511627776 = (-124816289009 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G026082P04LogY * q11EdgeS005G026082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G026082P04LogY) * q11EdgeS005G026082P04LogP6) / ((1 : Rat) - (q11EdgeS005G026082P04LogY ^ 2))))) + ((q11EdgeS005G026082P04LogUp - q11EdgeS005G026082P04LogDown) / q11EdgeS005G026082P04LogDown)) + ((q11EdgeS005G026082P04LogK : Rat) * L2.hi))) = q11EdgeS005G026082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G026082P04LogValue : QI := ⟨((-124816289011 : Rat) / 1099511627776), ((-124816289009 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G026082P04LogValue_exact : logI q11EdgeS005G026082P04LogArgument = q11EdgeS005G026082P04LogValue := by
  refine q11LogI082_exact q11EdgeS005G026082P04LogArgument q11EdgeS005G026082P04LogK q11EdgeS005G026082P04LogPositive q11EdgeS005G026082P04LogValue q11EdgeS005G026082P04LogK_exact q11EdgeS005G026082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G026082P04LogArgument = N3.frac (124545433563775108768938553409411290930124921) (139517540416232055270338490418914648025000000) := by simp only [q11EdgeS005G026082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (139517540416232055270338490418914648025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 139517540416232055270338490418914648025000000 < (124545433563775108768938553409411290930124921 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G026082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G026082P04LogPositive.lo = N3.frac (-124816289011) (1099511627776) := by simp only [q11EdgeS005G026082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G026082P04LogPositive.hi = N3.frac (-124816289009) (1099511627776) := by simp only [q11EdgeS005G026082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G026082P04LogValue.lo = N3.frac (-124816289011) (1099511627776) := by simp only [q11EdgeS005G026082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G026082P04LogValue.hi = N3.frac (-124816289009) (1099511627776) := by simp only [q11EdgeS005G026082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-124816289011 : Int) * 1099511627776 = (-124816289011 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G026082P04LogPositive.lo = q11EdgeS005G026082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-124816289009 : Int) * 1099511627776 = (-124816289009 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G026082P04LogPositive.hi = q11EdgeS005G026082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G026082P04AtanMagnitude : Rat := ((7437191250303202204661 : Rat) / 8320674243725000000000)
def q11EdgeS005G026082P04AtanReduced : Rat := ((7437191250303202204661 : Rat) / 8320674243725000000000)
def q11EdgeS005G026082P04AtanRatio : Rat := ((4786742270037808818644 : Rat) / 55594270725809606613983)
def q11EdgeS005G026082P04AtanDown : Rat := ((11833680693 : Rat) / 137438953472)
def q11EdgeS005G026082P04AtanUp : Rat := ((94669445545 : Rat) / 1099511627776)
def q11EdgeS005G026082P04AtanIndex : Nat := 3
theorem q11EdgeS005G026082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G026082P04AtanArgument = q11EdgeS005G026082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS005G026082P04AtanArgument = N3.frac (-7437191250303202204661) (8320674243725000000000) := by simp only [q11EdgeS005G026082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (8320674243725000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-7437191250303202204661 : Int) * 1 < (0 : Int) * 8320674243725000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G026082P04AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G026082P04AtanArgument) = N3.frac (7437191250303202204661) (8320674243725000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-7437191250303202204661) (8320674243725000000000))
  have hBridge8 : q11EdgeS005G026082P04AtanMagnitude = N3.frac (7437191250303202204661) (8320674243725000000000) := by simp only [q11EdgeS005G026082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (7437191250303202204661 : Int) * 8320674243725000000000 = (7437191250303202204661 : Int) * 8320674243725000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G026082P04AtanArgument) = q11EdgeS005G026082P04AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G026082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS005G026082P04AtanMagnitude = q11EdgeS005G026082P04AtanReduced := by
  have hBridge1 : q11EdgeS005G026082P04AtanMagnitude = N3.frac (7437191250303202204661) (8320674243725000000000) := by simp only [q11EdgeS005G026082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (8320674243725000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (7437191250303202204661 : Int) * 1 ≤ (1 : Int) * 8320674243725000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G026082P04AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G026082P04AtanReduced = N3.frac (7437191250303202204661) (8320674243725000000000) := by simp only [q11EdgeS005G026082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (7437191250303202204661 : Int) * 8320674243725000000000 = (7437191250303202204661 : Int) * 8320674243725000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G026082P04AtanMagnitude = q11EdgeS005G026082P04AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G026082P04AtanIndex_exact : atIdx q11EdgeS005G026082P04AtanReduced = q11EdgeS005G026082P04AtanIndex := by
  have hBridge1 : q11EdgeS005G026082P04AtanReduced = N3.frac (7437191250303202204661) (8320674243725000000000) := by simp only [q11EdgeS005G026082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (8320674243725000000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 8320674243725000000000 ≤ (7437191250303202204661 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G026082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (8320674243725000000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 8320674243725000000000 ≤ (7437191250303202204661 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G026082P04AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (8320674243725000000000 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 8320674243725000000000 ≤ (7437191250303202204661 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G026082P04AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G026082P04AtanIndex]
theorem q11EdgeS005G026082P04AtanRatio_exact : (q11EdgeS005G026082P04AtanReduced - (q11EdgeS005G026082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS005G026082P04AtanReduced * ((q11EdgeS005G026082P04AtanIndex : Rat) / 4)) = q11EdgeS005G026082P04AtanRatio := by
  have hBridge1 : q11EdgeS005G026082P04AtanReduced = N3.frac (7437191250303202204661) (8320674243725000000000) := by simp only [q11EdgeS005G026082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G026082P04AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G026082P04AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G026082P04AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G026082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((7437191250303202204661 : Int) * 4 - (3 : Int) * 8320674243725000000000) * (8320674243725000000000 : Int) = (1196685567509452204661 : Int) * 8320674243725000000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G026082P04AtanReduced - ((q11EdgeS005G026082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (1196685567509452204661) (8320674243725000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (33282696974900000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7437191250303202204661 : Int) * (3 : Int) * (33282696974900000000000 : Int) = (22311573750909606613983 : Int) * 8320674243725000000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G026082P04AtanReduced * ((q11EdgeS005G026082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (22311573750909606613983) (33282696974900000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (33282696974900000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (33282696974900000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 33282696974900000000000 + (22311573750909606613983 : Int) * 1) * (33282696974900000000000 : Int) = (55594270725809606613983 : Int) * 1 * 33282696974900000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G026082P04AtanReduced * ((q11EdgeS005G026082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (55594270725809606613983) (33282696974900000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (33282696974900000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (55594270725809606613983 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (55594270725809606613983 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1196685567509452204661 : Int) * 33282696974900000000000 * (55594270725809606613983 : Int) = (4786742270037808818644 : Int) * 8320674243725000000000 * (55594270725809606613983 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G026082P04AtanReduced - ((q11EdgeS005G026082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G026082P04AtanReduced * ((q11EdgeS005G026082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (4786742270037808818644) (55594270725809606613983) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G026082P04AtanRatio = N3.frac (4786742270037808818644) (55594270725809606613983) := by simp only [q11EdgeS005G026082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (55594270725809606613983 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (55594270725809606613983 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (4786742270037808818644 : Int) * 55594270725809606613983 = (4786742270037808818644 : Int) * 55594270725809606613983 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G026082P04AtanReduced - ((q11EdgeS005G026082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G026082P04AtanReduced * ((q11EdgeS005G026082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G026082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G026082P04AtanDown_exact : rdn q11EdgeS005G026082P04AtanRatio = q11EdgeS005G026082P04AtanDown := by
  have hBridge1 : q11EdgeS005G026082P04AtanRatio = N3.frac (4786742270037808818644) (55594270725809606613983) := by simp only [q11EdgeS005G026082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (55594270725809606613983 : Nat) := by decide +kernel
  have hInt3 : (94669445544 : Int) * 55594270725809606613983 ≤ (4786742270037808818644 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (4786742270037808818644 : Int) * 1099511627776 < ((94669445544 : Int)+1) * 55594270725809606613983 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G026082P04AtanRatio) = N3.frac (94669445544) 1099511627776 := root129_rdn_cert (94669445544 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G026082P04AtanDown = N3.frac (11833680693) (137438953472) := by simp only [q11EdgeS005G026082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (94669445544 : Int) * 137438953472 = (11833680693 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G026082P04AtanRatio) = q11EdgeS005G026082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G026082P04AtanUp_exact : rup q11EdgeS005G026082P04AtanRatio = q11EdgeS005G026082P04AtanUp := by
  have hBridge1 : q11EdgeS005G026082P04AtanRatio = N3.frac (4786742270037808818644) (55594270725809606613983) := by simp only [q11EdgeS005G026082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (55594270725809606613983 : Nat) := by decide +kernel
  have hInt3 : ((94669445545 : Int)-1) * 55594270725809606613983 < (4786742270037808818644 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (4786742270037808818644 : Int) * 1099511627776 ≤ (94669445545 : Int) * 55594270725809606613983 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G026082P04AtanRatio) = N3.frac (94669445545) 1099511627776 := root129_rup_cert (94669445545 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G026082P04AtanUp = N3.frac (94669445545) (1099511627776) := by simp only [q11EdgeS005G026082P04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (94669445545 : Int) * 1099511627776 = (94669445545 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G026082P04AtanRatio) = q11EdgeS005G026082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G026082P04AtanH0 : Rat := ((923611541647639909683659070604898749978512070482010535432329238815860944711952102913563326971480600092044690567893 : Rat) / (385 * 2 ^ 370))
def q11EdgeS005G026082P04AtanH1 : Rat := ((48799298870619231314473187219559602680030181684474485897480792750395533057831334247900331209 : Rat) / (1155 * 2 ^ 296))
def q11EdgeS005G026082P04AtanH2 : Rat := ((516246564870798828829890458028296465351387054382921491839146345090533 : Rat) / (385 * 2 ^ 222))
def q11EdgeS005G026082P04AtanH3 : Rat := ((3902437225228677936621442489805845644812652375 : Rat) / (77 * 2 ^ 148))
def q11EdgeS005G026082P04AtanH4 : Rat := ((206523801257569460760383 : Rat) / (99 * 2 ^ 74))
def q11EdgeS005G026082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G026082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G026082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G026082P04AtanP1 : Rat := ((140035998743880960249 : Rat) / (1 * 2 ^ 74))
def q11EdgeS005G026082P04AtanP2 : Rat := ((19610080944196229876692970024974318142001 : Rat) / (1 * 2 ^ 148))
def q11EdgeS005G026082P04AtanP3 : Rat := ((2746117270468867201949425061191272972110285043033725418318249 : Rat) / (1 * 2 ^ 222))
def q11EdgeS005G026082P04AtanP4 : Rat := ((384555274637928098667199068615531098792319654417779720353193432597880280800284001 : Rat) / (1 * 2 ^ 296))
def q11EdgeS005G026082P04AtanP5 : Rat := ((53851581956149696915583561270621235960378790306161720838274168215782117880939650727125018855791676249 : Rat) / (1 * 2 ^ 370))
def q11EdgeS005G026082P04AtanP6 : Rat := ((7541160063167381541439624107280205907893983917533866377705713342378589712298786053180678123552035561140154885207446426001 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS005G026082P04AtanH6_exact : hsum (-q11EdgeS005G026082P04AtanDown ^ 2) 6 0 = q11EdgeS005G026082P04AtanH6 := by
  have hBridge1 : q11EdgeS005G026082P04AtanDown = N3.frac (11833680693) (137438953472) := by simp only [q11EdgeS005G026082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11833680693 : Int) * (11833680693 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (140035998743880960249 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G026082P04AtanDown * q11EdgeS005G026082P04AtanDown) = N3.frac (140035998743880960249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P04AtanDown ^ 2) = (q11EdgeS005G026082P04AtanDown * q11EdgeS005G026082P04AtanDown) := pow_two q11EdgeS005G026082P04AtanDown
  have hBridge8 : (q11EdgeS005G026082P04AtanDown ^ 2) = N3.frac (140035998743880960249) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082P04AtanDown ^ 2)) = N3.frac (-140035998743880960249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (140035998743880960249) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082P04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G026082P04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G026082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G026082P04AtanH5_exact : hsum (-q11EdgeS005G026082P04AtanDown ^ 2) 5 1 = q11EdgeS005G026082P04AtanH5 := by
  have hBridge1 : q11EdgeS005G026082P04AtanDown = N3.frac (11833680693) (137438953472) := by simp only [q11EdgeS005G026082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11833680693 : Int) * (11833680693 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (140035998743880960249 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G026082P04AtanDown * q11EdgeS005G026082P04AtanDown) = N3.frac (140035998743880960249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P04AtanDown ^ 2) = (q11EdgeS005G026082P04AtanDown * q11EdgeS005G026082P04AtanDown) := pow_two q11EdgeS005G026082P04AtanDown
  have hBridge8 : (q11EdgeS005G026082P04AtanDown ^ 2) = N3.frac (140035998743880960249) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082P04AtanDown ^ 2)) = N3.frac (-140035998743880960249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (140035998743880960249) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082P04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G026082P04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G026082P04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G026082P04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-140035998743880960249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G026082P04AtanDown ^ 2)) * q11EdgeS005G026082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G026082P04AtanDown ^ 2)) * q11EdgeS005G026082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G026082P04AtanDown ^ 2)) * q11EdgeS005G026082P04AtanH6)) = q11EdgeS005G026082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G026082P04AtanDown ^ 2) 5 0 q11EdgeS005G026082P04AtanH6 q11EdgeS005G026082P04AtanH5 q11EdgeS005G026082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_05a5612ffe7b78ee : q11EdgeS005G026082P04AtanH4 = N3.frac (206523801257569460760383) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G026082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P04AtanH4_exact : hsum (-q11EdgeS005G026082P04AtanDown ^ 2) 4 2 = q11EdgeS005G026082P04AtanH4 := by
  have hBridge1 : q11EdgeS005G026082P04AtanDown = N3.frac (11833680693) (137438953472) := by simp only [q11EdgeS005G026082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11833680693 : Int) * (11833680693 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (140035998743880960249 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G026082P04AtanDown * q11EdgeS005G026082P04AtanDown) = N3.frac (140035998743880960249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P04AtanDown ^ 2) = (q11EdgeS005G026082P04AtanDown * q11EdgeS005G026082P04AtanDown) := pow_two q11EdgeS005G026082P04AtanDown
  have hBridge8 : (q11EdgeS005G026082P04AtanDown ^ 2) = N3.frac (140035998743880960249) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082P04AtanDown ^ 2)) = N3.frac (-140035998743880960249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (140035998743880960249) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082P04AtanH4 = N3.frac (206523801257569460760383) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_05a5612ffe7b78ee
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G026082P04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G026082P04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-140035998743880960249 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-140035998743880960249 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G026082P04AtanDown ^ 2)) * q11EdgeS005G026082P04AtanH5) = N3.frac (-140035998743880960249) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-140035998743880960249 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (206523801257569460760383 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G026082P04AtanDown ^ 2)) * q11EdgeS005G026082P04AtanH5)) = N3.frac (206523801257569460760383) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (206523801257569460760383 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (206523801257569460760383 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G026082P04AtanDown ^ 2)) * q11EdgeS005G026082P04AtanH5)) = q11EdgeS005G026082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G026082P04AtanDown ^ 2) 4 1 q11EdgeS005G026082P04AtanH5 q11EdgeS005G026082P04AtanH4 q11EdgeS005G026082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_77d2d07f789ef896 : q11EdgeS005G026082P04AtanH3 = N3.frac (3902437225228677936621442489805845644812652375) (((77 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G026082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P04AtanH3_exact : hsum (-q11EdgeS005G026082P04AtanDown ^ 2) 3 3 = q11EdgeS005G026082P04AtanH3 := by
  have hBridge1 : q11EdgeS005G026082P04AtanDown = N3.frac (11833680693) (137438953472) := by simp only [q11EdgeS005G026082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11833680693 : Int) * (11833680693 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (140035998743880960249 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G026082P04AtanDown * q11EdgeS005G026082P04AtanDown) = N3.frac (140035998743880960249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P04AtanDown ^ 2) = (q11EdgeS005G026082P04AtanDown * q11EdgeS005G026082P04AtanDown) := pow_two q11EdgeS005G026082P04AtanDown
  have hBridge8 : (q11EdgeS005G026082P04AtanDown ^ 2) = N3.frac (140035998743880960249) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082P04AtanDown ^ 2)) = N3.frac (-140035998743880960249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (140035998743880960249) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082P04AtanH3 = N3.frac (3902437225228677936621442489805845644812652375) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_77d2d07f789ef896
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G026082P04AtanH4 = N3.frac (206523801257569460760383) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_05a5612ffe7b78ee
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-140035998743880960249 : Int) * (206523801257569460760383 : Int) * (((11 * 2 ^ 148 : Nat) : Int) : Int) = (-3213418530387390898406275168609425748557263 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G026082P04AtanDown ^ 2)) * q11EdgeS005G026082P04AtanH4) = N3.frac (-3213418530387390898406275168609425748557263) (((11 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 148 : Nat) : Int) + (-3213418530387390898406275168609425748557263 : Int) * 7) * (((77 * 2 ^ 148 : Nat) : Int) : Int) = (3902437225228677936621442489805845644812652375 : Int) * 7 * ((11 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G026082P04AtanDown ^ 2)) * q11EdgeS005G026082P04AtanH4)) = N3.frac (3902437225228677936621442489805845644812652375) (((77 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (3902437225228677936621442489805845644812652375 : Int) * ((77 * 2 ^ 148 : Nat) : Int) = (3902437225228677936621442489805845644812652375 : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G026082P04AtanDown ^ 2)) * q11EdgeS005G026082P04AtanH4)) = q11EdgeS005G026082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G026082P04AtanDown ^ 2) 3 2 q11EdgeS005G026082P04AtanH4 q11EdgeS005G026082P04AtanH3 q11EdgeS005G026082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_48502bb230cbafc0 : q11EdgeS005G026082P04AtanH2 = N3.frac (516246564870798828829890458028296465351387054382921491839146345090533) (((385 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G026082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P04AtanH2_exact : hsum (-q11EdgeS005G026082P04AtanDown ^ 2) 2 4 = q11EdgeS005G026082P04AtanH2 := by
  have hBridge1 : q11EdgeS005G026082P04AtanDown = N3.frac (11833680693) (137438953472) := by simp only [q11EdgeS005G026082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11833680693 : Int) * (11833680693 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (140035998743880960249 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G026082P04AtanDown * q11EdgeS005G026082P04AtanDown) = N3.frac (140035998743880960249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P04AtanDown ^ 2) = (q11EdgeS005G026082P04AtanDown * q11EdgeS005G026082P04AtanDown) := pow_two q11EdgeS005G026082P04AtanDown
  have hBridge8 : (q11EdgeS005G026082P04AtanDown ^ 2) = N3.frac (140035998743880960249) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082P04AtanDown ^ 2)) = N3.frac (-140035998743880960249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (140035998743880960249) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082P04AtanH2 = N3.frac (516246564870798828829890458028296465351387054382921491839146345090533) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_48502bb230cbafc0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G026082P04AtanH3 = N3.frac (3902437225228677936621442489805845644812652375) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_77d2d07f789ef896
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-140035998743880960249 : Int) * (3902437225228677936621442489805845644812652375 : Int) * (((77 * 2 ^ 222 : Nat) : Int) : Int) = (-546481694370197443489916479366285023225595150196905684419630441375 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G026082P04AtanDown ^ 2)) * q11EdgeS005G026082P04AtanH3) = N3.frac (-546481694370197443489916479366285023225595150196905684419630441375) (((77 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 222 : Nat) : Int) + (-546481694370197443489916479366285023225595150196905684419630441375 : Int) * 5) * (((385 * 2 ^ 222 : Nat) : Int) : Int) = (516246564870798828829890458028296465351387054382921491839146345090533 : Int) * 5 * ((77 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G026082P04AtanDown ^ 2)) * q11EdgeS005G026082P04AtanH3)) = N3.frac (516246564870798828829890458028296465351387054382921491839146345090533) (((385 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (516246564870798828829890458028296465351387054382921491839146345090533 : Int) * ((385 * 2 ^ 222 : Nat) : Int) = (516246564870798828829890458028296465351387054382921491839146345090533 : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G026082P04AtanDown ^ 2)) * q11EdgeS005G026082P04AtanH3)) = q11EdgeS005G026082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G026082P04AtanDown ^ 2) 2 3 q11EdgeS005G026082P04AtanH3 q11EdgeS005G026082P04AtanH2 q11EdgeS005G026082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3c8dbf52b2805662 : q11EdgeS005G026082P04AtanH1 = N3.frac (48799298870619231314473187219559602680030181684474485897480792750395533057831334247900331209) (((1155 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G026082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P04AtanH1_exact : hsum (-q11EdgeS005G026082P04AtanDown ^ 2) 1 5 = q11EdgeS005G026082P04AtanH1 := by
  have hBridge1 : q11EdgeS005G026082P04AtanDown = N3.frac (11833680693) (137438953472) := by simp only [q11EdgeS005G026082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11833680693 : Int) * (11833680693 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (140035998743880960249 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G026082P04AtanDown * q11EdgeS005G026082P04AtanDown) = N3.frac (140035998743880960249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P04AtanDown ^ 2) = (q11EdgeS005G026082P04AtanDown * q11EdgeS005G026082P04AtanDown) := pow_two q11EdgeS005G026082P04AtanDown
  have hBridge8 : (q11EdgeS005G026082P04AtanDown ^ 2) = N3.frac (140035998743880960249) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082P04AtanDown ^ 2)) = N3.frac (-140035998743880960249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (140035998743880960249) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082P04AtanH1 = N3.frac (48799298870619231314473187219559602680030181684474485897480792750395533057831334247900331209) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_3c8dbf52b2805662
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G026082P04AtanH2 = N3.frac (516246564870798828829890458028296465351387054382921491839146345090533) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_48502bb230cbafc0
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-140035998743880960249 : Int) * (516246564870798828829890458028296465351387054382921491839146345090533 : Int) * (((385 * 2 ^ 296 : Nat) : Int) : Int) = (-72293103309780045453762385930353106756925512704035044483778937398088989241318414879222717 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G026082P04AtanDown ^ 2)) * q11EdgeS005G026082P04AtanH2) = N3.frac (-72293103309780045453762385930353106756925512704035044483778937398088989241318414879222717) (((385 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 296 : Nat) : Int) + (-72293103309780045453762385930353106756925512704035044483778937398088989241318414879222717 : Int) * 3) * (((1155 * 2 ^ 296 : Nat) : Int) : Int) = (48799298870619231314473187219559602680030181684474485897480792750395533057831334247900331209 : Int) * 3 * ((385 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G026082P04AtanDown ^ 2)) * q11EdgeS005G026082P04AtanH2)) = N3.frac (48799298870619231314473187219559602680030181684474485897480792750395533057831334247900331209) (((1155 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (48799298870619231314473187219559602680030181684474485897480792750395533057831334247900331209 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) = (48799298870619231314473187219559602680030181684474485897480792750395533057831334247900331209 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G026082P04AtanDown ^ 2)) * q11EdgeS005G026082P04AtanH2)) = q11EdgeS005G026082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G026082P04AtanDown ^ 2) 1 4 q11EdgeS005G026082P04AtanH2 q11EdgeS005G026082P04AtanH1 q11EdgeS005G026082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f3fa80eebd98e63d : q11EdgeS005G026082P04AtanH0 = N3.frac (923611541647639909683659070604898749978512070482010535432329238815860944711952102913563326971480600092044690567893) (((385 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G026082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P04AtanH0_exact : hsum (-q11EdgeS005G026082P04AtanDown ^ 2) 0 6 = q11EdgeS005G026082P04AtanH0 := by
  have hBridge1 : q11EdgeS005G026082P04AtanDown = N3.frac (11833680693) (137438953472) := by simp only [q11EdgeS005G026082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11833680693 : Int) * (11833680693 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (140035998743880960249 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G026082P04AtanDown * q11EdgeS005G026082P04AtanDown) = N3.frac (140035998743880960249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P04AtanDown ^ 2) = (q11EdgeS005G026082P04AtanDown * q11EdgeS005G026082P04AtanDown) := pow_two q11EdgeS005G026082P04AtanDown
  have hBridge8 : (q11EdgeS005G026082P04AtanDown ^ 2) = N3.frac (140035998743880960249) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082P04AtanDown ^ 2)) = N3.frac (-140035998743880960249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (140035998743880960249) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082P04AtanH0 = N3.frac (923611541647639909683659070604898749978512070482010535432329238815860944711952102913563326971480600092044690567893) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_f3fa80eebd98e63d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G026082P04AtanH1 = N3.frac (48799298870619231314473187219559602680030181684474485897480792750395533057831334247900331209) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_3c8dbf52b2805662
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-140035998743880960249 : Int) * (48799298870619231314473187219559602680030181684474485897480792750395533057831334247900331209 : Int) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (-2277886185116102079489759873329479694077017599605490395313153800997141349231129837565366151730613391265354370347 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G026082P04AtanDown ^ 2)) * q11EdgeS005G026082P04AtanH1) = N3.frac (-2277886185116102079489759873329479694077017599605490395313153800997141349231129837565366151730613391265354370347) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 370 : Nat) : Int) + (-2277886185116102079489759873329479694077017599605490395313153800997141349231129837565366151730613391265354370347 : Int) * 1) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (923611541647639909683659070604898749978512070482010535432329238815860944711952102913563326971480600092044690567893 : Int) * 1 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G026082P04AtanDown ^ 2)) * q11EdgeS005G026082P04AtanH1)) = N3.frac (923611541647639909683659070604898749978512070482010535432329238815860944711952102913563326971480600092044690567893) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (923611541647639909683659070604898749978512070482010535432329238815860944711952102913563326971480600092044690567893 : Int) * ((385 * 2 ^ 370 : Nat) : Int) = (923611541647639909683659070604898749978512070482010535432329238815860944711952102913563326971480600092044690567893 : Int) * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G026082P04AtanDown ^ 2)) * q11EdgeS005G026082P04AtanH1)) = q11EdgeS005G026082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G026082P04AtanDown ^ 2) 0 5 q11EdgeS005G026082P04AtanH1 q11EdgeS005G026082P04AtanH0 q11EdgeS005G026082P04AtanH1_exact hBridge33
theorem q11EdgeS005G026082P04AtanP0_exact : (q11EdgeS005G026082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G026082P04AtanP0 := by
  have hBridge1 : q11EdgeS005G026082P04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G026082P04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G026082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_06099c2ac6df5294 : q11EdgeS005G026082P04AtanP1 = N3.frac (140035998743880960249) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G026082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P04AtanP1_exact : (q11EdgeS005G026082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G026082P04AtanP1 := by
  have hBridge1 : q11EdgeS005G026082P04AtanP1 = N3.frac (140035998743880960249) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_06099c2ac6df5294
  have hBridge2 : q11EdgeS005G026082P04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G026082P04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082P04AtanDown = N3.frac (11833680693) (137438953472) := by simp only [q11EdgeS005G026082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11833680693 : Int) * (11833680693 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (140035998743880960249 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G026082P04AtanDown * q11EdgeS005G026082P04AtanDown) = N3.frac (140035998743880960249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P04AtanDown ^ 2) = (q11EdgeS005G026082P04AtanDown * q11EdgeS005G026082P04AtanDown) := pow_two q11EdgeS005G026082P04AtanDown
  have hBridge10 : (q11EdgeS005G026082P04AtanDown ^ 2) = N3.frac (140035998743880960249) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (140035998743880960249 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (140035998743880960249 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G026082P04AtanP0 * (q11EdgeS005G026082P04AtanDown ^ 2)) = N3.frac (140035998743880960249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (140035998743880960249 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (140035998743880960249 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082P04AtanP0 * (q11EdgeS005G026082P04AtanDown ^ 2)) = q11EdgeS005G026082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P04AtanDown ^ 2) 0 q11EdgeS005G026082P04AtanP0 q11EdgeS005G026082P04AtanP1 q11EdgeS005G026082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_445018c5ad7d4564 : q11EdgeS005G026082P04AtanP2 = N3.frac (19610080944196229876692970024974318142001) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G026082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P04AtanP2_exact : (q11EdgeS005G026082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G026082P04AtanP2 := by
  have hBridge1 : q11EdgeS005G026082P04AtanP2 = N3.frac (19610080944196229876692970024974318142001) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_445018c5ad7d4564
  have hBridge2 : q11EdgeS005G026082P04AtanP1 = N3.frac (140035998743880960249) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_06099c2ac6df5294
  have hBridge3 : q11EdgeS005G026082P04AtanDown = N3.frac (11833680693) (137438953472) := by simp only [q11EdgeS005G026082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11833680693 : Int) * (11833680693 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (140035998743880960249 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G026082P04AtanDown * q11EdgeS005G026082P04AtanDown) = N3.frac (140035998743880960249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P04AtanDown ^ 2) = (q11EdgeS005G026082P04AtanDown * q11EdgeS005G026082P04AtanDown) := pow_two q11EdgeS005G026082P04AtanDown
  have hBridge10 : (q11EdgeS005G026082P04AtanDown ^ 2) = N3.frac (140035998743880960249) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (140035998743880960249 : Int) * (140035998743880960249 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (19610080944196229876692970024974318142001 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G026082P04AtanP1 * (q11EdgeS005G026082P04AtanDown ^ 2)) = N3.frac (19610080944196229876692970024974318142001) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19610080944196229876692970024974318142001 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (19610080944196229876692970024974318142001 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082P04AtanP1 * (q11EdgeS005G026082P04AtanDown ^ 2)) = q11EdgeS005G026082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P04AtanDown ^ 2) 1 q11EdgeS005G026082P04AtanP1 q11EdgeS005G026082P04AtanP2 q11EdgeS005G026082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_967bae98a56e04db : q11EdgeS005G026082P04AtanP3 = N3.frac (2746117270468867201949425061191272972110285043033725418318249) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G026082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P04AtanP3_exact : (q11EdgeS005G026082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G026082P04AtanP3 := by
  have hBridge1 : q11EdgeS005G026082P04AtanP3 = N3.frac (2746117270468867201949425061191272972110285043033725418318249) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_967bae98a56e04db
  have hBridge2 : q11EdgeS005G026082P04AtanP2 = N3.frac (19610080944196229876692970024974318142001) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_445018c5ad7d4564
  have hBridge3 : q11EdgeS005G026082P04AtanDown = N3.frac (11833680693) (137438953472) := by simp only [q11EdgeS005G026082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11833680693 : Int) * (11833680693 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (140035998743880960249 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G026082P04AtanDown * q11EdgeS005G026082P04AtanDown) = N3.frac (140035998743880960249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P04AtanDown ^ 2) = (q11EdgeS005G026082P04AtanDown * q11EdgeS005G026082P04AtanDown) := pow_two q11EdgeS005G026082P04AtanDown
  have hBridge10 : (q11EdgeS005G026082P04AtanDown ^ 2) = N3.frac (140035998743880960249) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19610080944196229876692970024974318142001 : Int) * (140035998743880960249 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (2746117270468867201949425061191272972110285043033725418318249 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G026082P04AtanP2 * (q11EdgeS005G026082P04AtanDown ^ 2)) = N3.frac (2746117270468867201949425061191272972110285043033725418318249) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2746117270468867201949425061191272972110285043033725418318249 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (2746117270468867201949425061191272972110285043033725418318249 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082P04AtanP2 * (q11EdgeS005G026082P04AtanDown ^ 2)) = q11EdgeS005G026082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P04AtanDown ^ 2) 2 q11EdgeS005G026082P04AtanP2 q11EdgeS005G026082P04AtanP3 q11EdgeS005G026082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_79f0fcae2e8c9e77 : q11EdgeS005G026082P04AtanP4 = N3.frac (384555274637928098667199068615531098792319654417779720353193432597880280800284001) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G026082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P04AtanP4_exact : (q11EdgeS005G026082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G026082P04AtanP4 := by
  have hBridge1 : q11EdgeS005G026082P04AtanP4 = N3.frac (384555274637928098667199068615531098792319654417779720353193432597880280800284001) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_79f0fcae2e8c9e77
  have hBridge2 : q11EdgeS005G026082P04AtanP3 = N3.frac (2746117270468867201949425061191272972110285043033725418318249) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_967bae98a56e04db
  have hBridge3 : q11EdgeS005G026082P04AtanDown = N3.frac (11833680693) (137438953472) := by simp only [q11EdgeS005G026082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11833680693 : Int) * (11833680693 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (140035998743880960249 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G026082P04AtanDown * q11EdgeS005G026082P04AtanDown) = N3.frac (140035998743880960249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P04AtanDown ^ 2) = (q11EdgeS005G026082P04AtanDown * q11EdgeS005G026082P04AtanDown) := pow_two q11EdgeS005G026082P04AtanDown
  have hBridge10 : (q11EdgeS005G026082P04AtanDown ^ 2) = N3.frac (140035998743880960249) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2746117270468867201949425061191272972110285043033725418318249 : Int) * (140035998743880960249 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (384555274637928098667199068615531098792319654417779720353193432597880280800284001 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G026082P04AtanP3 * (q11EdgeS005G026082P04AtanDown ^ 2)) = N3.frac (384555274637928098667199068615531098792319654417779720353193432597880280800284001) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (384555274637928098667199068615531098792319654417779720353193432597880280800284001 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (384555274637928098667199068615531098792319654417779720353193432597880280800284001 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082P04AtanP3 * (q11EdgeS005G026082P04AtanDown ^ 2)) = q11EdgeS005G026082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P04AtanDown ^ 2) 3 q11EdgeS005G026082P04AtanP3 q11EdgeS005G026082P04AtanP4 q11EdgeS005G026082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5b8708980ac550cd : q11EdgeS005G026082P04AtanP5 = N3.frac (53851581956149696915583561270621235960378790306161720838274168215782117880939650727125018855791676249) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G026082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P04AtanP5_exact : (q11EdgeS005G026082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G026082P04AtanP5 := by
  have hBridge1 : q11EdgeS005G026082P04AtanP5 = N3.frac (53851581956149696915583561270621235960378790306161720838274168215782117880939650727125018855791676249) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_5b8708980ac550cd
  have hBridge2 : q11EdgeS005G026082P04AtanP4 = N3.frac (384555274637928098667199068615531098792319654417779720353193432597880280800284001) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_79f0fcae2e8c9e77
  have hBridge3 : q11EdgeS005G026082P04AtanDown = N3.frac (11833680693) (137438953472) := by simp only [q11EdgeS005G026082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11833680693 : Int) * (11833680693 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (140035998743880960249 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G026082P04AtanDown * q11EdgeS005G026082P04AtanDown) = N3.frac (140035998743880960249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P04AtanDown ^ 2) = (q11EdgeS005G026082P04AtanDown * q11EdgeS005G026082P04AtanDown) := pow_two q11EdgeS005G026082P04AtanDown
  have hBridge10 : (q11EdgeS005G026082P04AtanDown ^ 2) = N3.frac (140035998743880960249) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (384555274637928098667199068615531098792319654417779720353193432597880280800284001 : Int) * (140035998743880960249 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (53851581956149696915583561270621235960378790306161720838274168215782117880939650727125018855791676249 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G026082P04AtanP4 * (q11EdgeS005G026082P04AtanDown ^ 2)) = N3.frac (53851581956149696915583561270621235960378790306161720838274168215782117880939650727125018855791676249) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (53851581956149696915583561270621235960378790306161720838274168215782117880939650727125018855791676249 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (53851581956149696915583561270621235960378790306161720838274168215782117880939650727125018855791676249 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082P04AtanP4 * (q11EdgeS005G026082P04AtanDown ^ 2)) = q11EdgeS005G026082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P04AtanDown ^ 2) 4 q11EdgeS005G026082P04AtanP4 q11EdgeS005G026082P04AtanP5 q11EdgeS005G026082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_162194af1b736508 : q11EdgeS005G026082P04AtanP6 = N3.frac (7541160063167381541439624107280205907893983917533866377705713342378589712298786053180678123552035561140154885207446426001) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS005G026082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P04AtanP6_exact : (q11EdgeS005G026082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G026082P04AtanP6 := by
  have hBridge1 : q11EdgeS005G026082P04AtanP6 = N3.frac (7541160063167381541439624107280205907893983917533866377705713342378589712298786053180678123552035561140154885207446426001) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_162194af1b736508
  have hBridge2 : q11EdgeS005G026082P04AtanP5 = N3.frac (53851581956149696915583561270621235960378790306161720838274168215782117880939650727125018855791676249) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_5b8708980ac550cd
  have hBridge3 : q11EdgeS005G026082P04AtanDown = N3.frac (11833680693) (137438953472) := by simp only [q11EdgeS005G026082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11833680693 : Int) * (11833680693 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (140035998743880960249 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G026082P04AtanDown * q11EdgeS005G026082P04AtanDown) = N3.frac (140035998743880960249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P04AtanDown ^ 2) = (q11EdgeS005G026082P04AtanDown * q11EdgeS005G026082P04AtanDown) := pow_two q11EdgeS005G026082P04AtanDown
  have hBridge10 : (q11EdgeS005G026082P04AtanDown ^ 2) = N3.frac (140035998743880960249) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (53851581956149696915583561270621235960378790306161720838274168215782117880939650727125018855791676249 : Int) * (140035998743880960249 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (7541160063167381541439624107280205907893983917533866377705713342378589712298786053180678123552035561140154885207446426001 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G026082P04AtanP5 * (q11EdgeS005G026082P04AtanDown ^ 2)) = N3.frac (7541160063167381541439624107280205907893983917533866377705713342378589712298786053180678123552035561140154885207446426001) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7541160063167381541439624107280205907893983917533866377705713342378589712298786053180678123552035561140154885207446426001 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (7541160063167381541439624107280205907893983917533866377705713342378589712298786053180678123552035561140154885207446426001 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082P04AtanP5 * (q11EdgeS005G026082P04AtanDown ^ 2)) = q11EdgeS005G026082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P04AtanDown ^ 2) 5 q11EdgeS005G026082P04AtanP5 q11EdgeS005G026082P04AtanP6 q11EdgeS005G026082P04AtanP5_exact hBridge19
def q11EdgeS005G026082P04AtanSeries : QI := ⟨((2683936455554183353015555352126310139456208412515273755090515383671606809342159026501486924748199589373082224383500933699567581164279800498965742203 : Rat) / (5005 * 2 ^ 481)), ((2683936455582672597374806884840153393630681309148298908229822938987502439376682175887755209632765800263209640450184486513200322434738848483371613573 : Rat) / (5005 * 2 ^ 481))⟩
def q11EdgeS005G026082P04AtanShifted : QI := ⟨((2173663280211534156740151375321195203223424565450058121093361804747890842917185661744241423215496592276810696444385291989277926602639619450703328067058500727327627 : Rat) / (477313995361328125 * 2 ^ 481)), ((2173663280214251102807055465792701926285043626434026354951456117675515735271638110641805191219928513734819622851088202168887474108112215455150245181940938980340853 : Rat) / (477313995361328125 * 2 ^ 481))⟩
def q11EdgeS005G026082P04AtanPositive : QI := ⟨((2173663280211534156740151375321195203223424565450058121093361804747890842917185661744241423215496592276810696444385291989277926602639619450703328067058500727327627 : Rat) / (477313995361328125 * 2 ^ 481)), ((2173663280214251102807055465792701926285043626434026354951456117675515735271638110641805191219928513734819622851088202168887474108112215455150245181940938980340853 : Rat) / (477313995361328125 * 2 ^ 481))⟩
def q11EdgeS005G026082P04AtanValue : QI := ⟨((-400986745025 : Rat) / 549755813888), ((-6265417891 : Rat) / 8589934592)⟩
private theorem root158SharedFracBridge_53a0331d87f72f5f : q11EdgeS005G026082P04AtanSeries.lo = N3.frac (2683936455554183353015555352126310139456208412515273755090515383671606809342159026501486924748199589373082224383500933699567581164279800498965742203) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G026082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_67159561df169248 : q11EdgeS005G026082P04AtanSeries.hi = N3.frac (2683936455582672597374806884840153393630681309148298908229822938987502439376682175887755209632765800263209640450184486513200322434738848483371613573) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G026082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P04AtanSeries_exact : atser q11EdgeS005G026082P04AtanRatio = q11EdgeS005G026082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G026082P04AtanRatio q11EdgeS005G026082P04AtanDown q11EdgeS005G026082P04AtanUp q11EdgeS005G026082P04AtanH0 q11EdgeS005G026082P04AtanP6 q11EdgeS005G026082P04AtanSeries
    q11EdgeS005G026082P04AtanDown_exact q11EdgeS005G026082P04AtanUp_exact q11EdgeS005G026082P04AtanH0_exact q11EdgeS005G026082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G026082P04AtanDown = N3.frac (11833680693) (137438953472) := by simp only [q11EdgeS005G026082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G026082P04AtanUp = N3.frac (94669445545) (1099511627776) := by simp only [q11EdgeS005G026082P04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G026082P04AtanH0 = N3.frac (923611541647639909683659070604898749978512070482010535432329238815860944711952102913563326971480600092044690567893) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_f3fa80eebd98e63d
  have hBridge7 : q11EdgeS005G026082P04AtanP6 = N3.frac (7541160063167381541439624107280205907893983917533866377705713342378589712298786053180678123552035561140154885207446426001) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_162194af1b736508
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (137438953472 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 137438953472 ≤ (11833680693 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G026082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (11833680693 : Int) * (923611541647639909683659070604898749978512070482010535432329238815860944711952102913563326971480600092044690567893 : Int) * (((385 * 2 ^ 407 : Nat) : Int) : Int) = (10929724068227641808239780081411514168840552453330423276968146921394639843610568046588983390215256138933283277666434599789849 : Int) * 137438953472 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G026082P04AtanDown * q11EdgeS005G026082P04AtanH0) = N3.frac (10929724068227641808239780081411514168840552453330423276968146921394639843610568046588983390215256138933283277666434599789849) (((385 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (11833680693 : Int) * (7541160063167381541439624107280205907893983917533866377705713342378589712298786053180678123552035561140154885207446426001 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (89239680242326503374298659223499133393309573775773018727497945615498015774998569164861861951325191800713671932108990071199886898693 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G026082P04AtanDown * q11EdgeS005G026082P04AtanP6) = N3.frac (89239680242326503374298659223499133393309573775773018727497945615498015774998569164861861951325191800713671932108990071199886898693) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (89239680242326503374298659223499133393309573775773018727497945615498015774998569164861861951325191800713671932108990071199886898693 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (89239680242326503374298659223499133393309573775773018727497945615498015774998569164861861951325191800713671932108990071199886898693 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G026082P04AtanDown * q11EdgeS005G026082P04AtanP6) / (13 : Rat)) = N3.frac (89239680242326503374298659223499133393309573775773018727497945615498015774998569164861861951325191800713671932108990071199886898693) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((10929724068227641808239780081411514168840552453330423276968146921394639843610568046588983390215256138933283277666434599789849 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (89239680242326503374298659223499133393309573775773018727497945615498015774998569164861861951325191800713671932108990071199886898693 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (2683936455554183353015555352126310139456208412515273755090515383671606809342159026501486924748199589373082224383500933699567581164279800498965742203 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G026082P04AtanDown * q11EdgeS005G026082P04AtanH0) - ((q11EdgeS005G026082P04AtanDown * q11EdgeS005G026082P04AtanP6) / (13 : Rat))) = N3.frac (2683936455554183353015555352126310139456208412515273755090515383671606809342159026501486924748199589373082224383500933699567581164279800498965742203) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((10929724068227641808239780081411514168840552453330423276968146921394639843610568046588983390215256138933283277666434599789849 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (89239680242326503374298659223499133393309573775773018727497945615498015774998569164861861951325191800713671932108990071199886898693 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (2683936455554252067569341943533908349423810506847986603462322728896026982760282959973633673646456533006784744781187483226955305086634624411877735813 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G026082P04AtanDown * q11EdgeS005G026082P04AtanH0) + ((q11EdgeS005G026082P04AtanDown * q11EdgeS005G026082P04AtanP6) / (13 : Rat))) = N3.frac (2683936455554252067569341943533908349423810506847986603462322728896026982760282959973633673646456533006784744781187483226955305086634624411877735813) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((94669445545 : Int) * 137438953472 - (11833680693 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := by decide +kernel
  have hBridge43 : (q11EdgeS005G026082P04AtanUp - q11EdgeS005G026082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((2683936455554252067569341943533908349423810506847986603462322728896026982760282959973633673646456533006784744781187483226955305086634624411877735813 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 481 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (2683936455582672597374806884840153393630681309148298908229822938987502439376682175887755209632765800263209640450184486513200322434738848483371613573 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G026082P04AtanDown * q11EdgeS005G026082P04AtanH0) + ((q11EdgeS005G026082P04AtanDown * q11EdgeS005G026082P04AtanP6) / (13 : Rat))) + (q11EdgeS005G026082P04AtanUp - q11EdgeS005G026082P04AtanDown)) = N3.frac (2683936455582672597374806884840153393630681309148298908229822938987502439376682175887755209632765800263209640450184486513200322434738848483371613573) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G026082P04AtanSeries.lo = N3.frac (2683936455554183353015555352126310139456208412515273755090515383671606809342159026501486924748199589373082224383500933699567581164279800498965742203) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_53a0331d87f72f5f
  have hBridge52 : q11EdgeS005G026082P04AtanSeries.hi = N3.frac (2683936455582672597374806884840153393630681309148298908229822938987502439376682175887755209632765800263209640450184486513200322434738848483371613573) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_67159561df169248
  have hInt53 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (2683936455554183353015555352126310139456208412515273755090515383671606809342159026501486924748199589373082224383500933699567581164279800498965742203 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (2683936455554183353015555352126310139456208412515273755090515383671606809342159026501486924748199589373082224383500933699567581164279800498965742203 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G026082P04AtanDown * q11EdgeS005G026082P04AtanH0) - ((q11EdgeS005G026082P04AtanDown * q11EdgeS005G026082P04AtanP6) / (13 : Rat))) = q11EdgeS005G026082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (2683936455582672597374806884840153393630681309148298908229822938987502439376682175887755209632765800263209640450184486513200322434738848483371613573 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (2683936455582672597374806884840153393630681309148298908229822938987502439376682175887755209632765800263209640450184486513200322434738848483371613573 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G026082P04AtanDown * q11EdgeS005G026082P04AtanH0) + ((q11EdgeS005G026082P04AtanDown * q11EdgeS005G026082P04AtanP6) / (13 : Rat))) + (q11EdgeS005G026082P04AtanUp - q11EdgeS005G026082P04AtanDown)) = q11EdgeS005G026082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_eaabf9c89b601d09 : q11EdgeS005G026082P04AtanShifted.lo = N3.frac (2173663280211534156740151375321195203223424565450058121093361804747890842917185661744241423215496592276810696444385291989277926602639619450703328067058500727327627) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G026082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_50dc18e92724458b : q11EdgeS005G026082P04AtanShifted.hi = N3.frac (2173663280214251102807055465792701926285043626434026354951456117675515735271638110641805191219928513734819622851088202168887474108112215455150245181940938980340853) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G026082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P04AtanShifted_exact : atanS q11EdgeS005G026082P04AtanReduced = q11EdgeS005G026082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G026082P04AtanReduced q11EdgeS005G026082P04AtanRatio q11EdgeS005G026082P04AtanIndex q11EdgeS005G026082P04AtanSeries q11EdgeS005G026082P04AtanShifted
    q11EdgeS005G026082P04AtanIndex_exact q11EdgeS005G026082P04AtanRatio_exact q11EdgeS005G026082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G026082P04AtanSeries.lo = N3.frac (2683936455554183353015555352126310139456208412515273755090515383671606809342159026501486924748199589373082224383500933699567581164279800498965742203) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_53a0331d87f72f5f
  have hBridge9 : q11EdgeS005G026082P04AtanSeries.hi = N3.frac (2683936455582672597374806884840153393630681309148298908229822938987502439376682175887755209632765800263209640450184486513200322434738848483371613573) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_67159561df169248
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((643501108793284386802 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (2683936455554183353015555352126310139456208412515273755090515383671606809342159026501486924748199589373082224383500933699567581164279800498965742203 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) = (2173663280211534156740151375321195203223424565450058121093361804747890842917185661744241423215496592276810696444385291989277926602639619450703328067058500727327627 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G026082P04AtanSeries.lo) = N3.frac (2173663280211534156740151375321195203223424565450058121093361804747890842917185661744241423215496592276810696444385291989277926602639619450703328067058500727327627) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((643501108793284386803 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (2683936455582672597374806884840153393630681309148298908229822938987502439376682175887755209632765800263209640450184486513200322434738848483371613573 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) = (2173663280214251102807055465792701926285043626434026354951456117675515735271638110641805191219928513734819622851088202168887474108112215455150245181940938980340853 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G026082P04AtanSeries.hi) = N3.frac (2173663280214251102807055465792701926285043626434026354951456117675515735271638110641805191219928513734819622851088202168887474108112215455150245181940938980340853) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G026082P04AtanShifted.lo = N3.frac (2173663280211534156740151375321195203223424565450058121093361804747890842917185661744241423215496592276810696444385291989277926602639619450703328067058500727327627) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_eaabf9c89b601d09
  have hBridge21 : q11EdgeS005G026082P04AtanShifted.hi = N3.frac (2173663280214251102807055465792701926285043626434026354951456117675515735271638110641805191219928513734819622851088202168887474108112215455150245181940938980340853) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_50dc18e92724458b
  have hInt22 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (2173663280211534156740151375321195203223424565450058121093361804747890842917185661744241423215496592276810696444385291989277926602639619450703328067058500727327627 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (2173663280211534156740151375321195203223424565450058121093361804747890842917185661744241423215496592276810696444385291989277926602639619450703328067058500727327627 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G026082P04AtanSeries.lo) = q11EdgeS005G026082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (2173663280214251102807055465792701926285043626434026354951456117675515735271638110641805191219928513734819622851088202168887474108112215455150245181940938980340853 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (2173663280214251102807055465792701926285043626434026354951456117675515735271638110641805191219928513734819622851088202168887474108112215455150245181940938980340853 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G026082P04AtanSeries.hi) = q11EdgeS005G026082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G026082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_57ade1b912f8e64f : q11EdgeS005G026082P04AtanPositive.lo = N3.frac (2173663280211534156740151375321195203223424565450058121093361804747890842917185661744241423215496592276810696444385291989277926602639619450703328067058500727327627) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G026082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_688f33d4d2853ad3 : q11EdgeS005G026082P04AtanPositive.hi = N3.frac (2173663280214251102807055465792701926285043626434026354951456117675515735271638110641805191219928513734819622851088202168887474108112215455150245181940938980340853) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G026082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P04AtanPositive_exact : atanP q11EdgeS005G026082P04AtanMagnitude = q11EdgeS005G026082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G026082P04AtanMagnitude q11EdgeS005G026082P04AtanReduced q11EdgeS005G026082P04AtanShifted q11EdgeS005G026082P04AtanPositive
    q11EdgeS005G026082P04AtanReduced_exact q11EdgeS005G026082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G026082P04AtanMagnitude = N3.frac (7437191250303202204661) (8320674243725000000000) := by simp only [q11EdgeS005G026082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (8320674243725000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (7437191250303202204661 : Int) * 1 ≤ (1 : Int) * 8320674243725000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G026082P04AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G026082P04AtanShifted.lo = N3.frac (2173663280211534156740151375321195203223424565450058121093361804747890842917185661744241423215496592276810696444385291989277926602639619450703328067058500727327627) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_eaabf9c89b601d09
  have hBridge10 : q11EdgeS005G026082P04AtanShifted.hi = N3.frac (2173663280214251102807055465792701926285043626434026354951456117675515735271638110641805191219928513734819622851088202168887474108112215455150245181940938980340853) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_50dc18e92724458b
  have hBridge11 : q11EdgeS005G026082P04AtanPositive.lo = N3.frac (2173663280211534156740151375321195203223424565450058121093361804747890842917185661744241423215496592276810696444385291989277926602639619450703328067058500727327627) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_57ade1b912f8e64f
  have hBridge12 : q11EdgeS005G026082P04AtanPositive.hi = N3.frac (2173663280214251102807055465792701926285043626434026354951456117675515735271638110641805191219928513734819622851088202168887474108112215455150245181940938980340853) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_688f33d4d2853ad3
  have hInt13 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt14 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt15 : (2173663280211534156740151375321195203223424565450058121093361804747890842917185661744241423215496592276810696444385291989277926602639619450703328067058500727327627 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (2173663280211534156740151375321195203223424565450058121093361804747890842917185661744241423215496592276810696444385291989277926602639619450703328067058500727327627 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G026082P04AtanShifted.lo = q11EdgeS005G026082P04AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt19 : (2173663280214251102807055465792701926285043626434026354951456117675515735271638110641805191219928513734819622851088202168887474108112215455150245181940938980340853 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (2173663280214251102807055465792701926285043626434026354951456117675515735271638110641805191219928513734819622851088202168887474108112215455150245181940938980340853 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G026082P04AtanShifted.hi = q11EdgeS005G026082P04AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G026082P04AtanValue_exact : atanI q11EdgeS005G026082P04AtanArgument = q11EdgeS005G026082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G026082P04AtanArgument q11EdgeS005G026082P04AtanMagnitude q11EdgeS005G026082P04AtanPositive q11EdgeS005G026082P04AtanValue
    q11EdgeS005G026082P04AtanMagnitude_exact q11EdgeS005G026082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G026082P04AtanArgument = N3.frac (-7437191250303202204661) (8320674243725000000000) := by simp only [q11EdgeS005G026082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (8320674243725000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-7437191250303202204661 : Int) * 1 < (0 : Int) * 8320674243725000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G026082P04AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G026082P04AtanPositive.lo = N3.frac (2173663280211534156740151375321195203223424565450058121093361804747890842917185661744241423215496592276810696444385291989277926602639619450703328067058500727327627) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_57ade1b912f8e64f
  have hBridge10 : q11EdgeS005G026082P04AtanPositive.hi = N3.frac (2173663280214251102807055465792701926285043626434026354951456117675515735271638110641805191219928513734819622851088202168887474108112215455150245181940938980340853) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_688f33d4d2853ad3
  have hBridge11 : (-q11EdgeS005G026082P04AtanPositive.hi) = N3.frac (-2173663280214251102807055465792701926285043626434026354951456117675515735271638110641805191219928513734819622851088202168887474108112215455150245181940938980340853) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (2173663280214251102807055465792701926285043626434026354951456117675515735271638110641805191219928513734819622851088202168887474108112215455150245181940938980340853) (((477313995361328125 * 2 ^ 481 : Nat) : Int)))
  have hInt12 : 0 < ((477313995361328125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : (-801973490050 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) ≤ (-2173663280214251102807055465792701926285043626434026354951456117675515735271638110641805191219928513734819622851088202168887474108112215455150245181940938980340853 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2032234504402663333977586103732740086514697840678267371528113299088186777397821797248192027571949399358475632116426002586625120852252093947416902631539054657667072 rfl
  have hInt14 : (-2173663280214251102807055465792701926285043626434026354951456117675515735271638110641805191219928513734819622851088202168887474108112215455150245181940938980340853 : Int) * 1099511627776 < ((-801973490050 : Int)+1) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 947874041726857295536134243693635752770529687710362658159783540611555645238768574589830594695349740742944539671339528493948365146824342659559097368460945342332927 rfl
  have hBridge15 : (rdn (-q11EdgeS005G026082P04AtanPositive.hi)) = N3.frac (-801973490050) 1099511627776 := root129_rdn_cert (-801973490050 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G026082P04AtanPositive.lo) = N3.frac (-2173663280211534156740151375321195203223424565450058121093361804747890842917185661744241423215496592276810696444385291989277926602639619450703328067058500727327627) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (2173663280211534156740151375321195203223424565450058121093361804747890842917185661744241423215496592276810696444385291989277926602639619450703328067058500727327627) (((477313995361328125 * 2 ^ 481 : Nat) : Int)))
  have hInt17 : 0 < ((477313995361328125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((-801973490048 : Int)-1) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) < (-2173663280211534156740151375321195203223424565450058121093361804747890842917185661744241423215496592276810696444385291989277926602639619450703328067058500727327627 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2039439750874460219662994177114776339740995361478751942221381929569233603311026664723138549775428164629162829147474573359025935863039228909784181077920910774632447 rfl
  have hInt19 : (-2173663280211534156740151375321195203223424565450058121093361804747890842917185661744241423215496592276810696444385291989277926602639619450703328067058500727327627 : Int) * 1099511627776 ≤ (-801973490048 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 940668795255060409850726170311599499544232166909878087466514910130508819325563707114884072491870975472257342640290957721547550136037207697191818922079089225367552 rfl
  have hBridge20 : (rup (-q11EdgeS005G026082P04AtanPositive.lo)) = N3.frac (-801973490048) 1099511627776 := root129_rup_cert (-801973490048 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G026082P04AtanValue.lo = N3.frac (-400986745025) (549755813888) := by simp only [q11EdgeS005G026082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G026082P04AtanValue.hi = N3.frac (-6265417891) (8589934592) := by simp only [q11EdgeS005G026082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-801973490050 : Int) * 549755813888 = (-400986745025 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G026082P04AtanPositive.hi)) = q11EdgeS005G026082P04AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-801973490048 : Int) * 8589934592 = (-6265417891 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G026082P04AtanPositive.lo)) = q11EdgeS005G026082P04AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G026082P04 : EV := ⟨⟨((166652585695 : Rat) / 1099511627776), ((83326292849 : Rat) / 549755813888)⟩, ⟨((-124816289011 : Rat) / 2199023255552), ((-124816289009 : Rat) / 2199023255552)⟩, ⟨((-400986745025 : Rat) / 549755813888), ((-6265417891 : Rat) / 8589934592)⟩⟩
theorem q11EdgeS005G026082P04AtU_exact : edge q11EdgeS005G026082P04U q11EdgeS005G026082Y = q11EdgeS005G026082P04 := by
  refine q11Edge082_exact q11EdgeS005G026082P04U q11EdgeS005G026082Y q11EdgeS005G026082P04LogArgument q11EdgeS005G026082P04AtanArgument q11EdgeS005G026082P04LogValue q11EdgeS005G026082P04AtanValue q11EdgeS005G026082P04
    q11EdgeS005G026082P04LogArgument_exact q11EdgeS005G026082P04AtanArgument_exact q11EdgeS005G026082P04LogValue_exact q11EdgeS005G026082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G026082P04U = N3.frac (-7437191250303202204661) (11811754332707400805000) := by simp only [q11EdgeS005G026082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (11811754332707400805000 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-7437191250303202204661 : Int) * 1 < (0 : Int) * 11811754332707400805000 := by decide +kernel
  have hBridge19 : q11EdgeS005G026082P04U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (2362350866541480161 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 2362350866541480161 ≤ (1664134848745000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G026082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G026082P04LogValue.lo = N3.frac (-124816289011) (1099511627776) := by simp only [q11EdgeS005G026082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G026082P04LogValue.hi = N3.frac (-124816289009) (1099511627776) := by simp only [q11EdgeS005G026082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-124816289011 : Int) * (2199023255552 : Int) = (-124816289011 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P04LogValue.lo) = N3.frac (-124816289011) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-124816289009 : Int) * (2199023255552 : Int) = (-124816289009 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P04LogValue.hi) = N3.frac (-124816289009) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G026082P04AtanValue.lo = N3.frac (-400986745025) (549755813888) := by simp only [q11EdgeS005G026082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G026082P04AtanValue.hi = N3.frac (-6265417891) (8589934592) := by simp only [q11EdgeS005G026082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-124816289009 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2323839544561 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P04LogValue.hi) - (1 : Rat)) = N3.frac (-2323839544561) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (25974322466490669872455205519360000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-7437191250303202204661 : Int) * (-2323839544561 : Int) * (25974322466490669872455205519360000 : Int) = (17282839127917647564439309351398821 : Int) * 11811754332707400805000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G026082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P04LogValue.hi) - (1 : Rat))) = N3.frac (17282839127917647564439309351398821) (25974322466490669872455205519360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (20292439426945835837855629312 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (1664134848745000000 : Int) * (-400986745025 : Int) * (20292439426945835837855629312 : Int) = (-10426500254389504003806640625 : Int) * 2362350866541480161 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G026082Y * q11EdgeS005G026082P04AtanValue.lo) = N3.frac (-10426500254389504003806640625) (20292439426945835837855629312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (25974322466490669872455205519360000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (20292439426945835837855629312 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (25974322466490669872455205519360000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((17282839127917647564439309351398821 : Int) * 20292439426945835837855629312 + (-10426500254389504003806640625 : Int) * 25974322466490669872455205519360000) * (25974322466490669872455205519360000 : Int) = (3936918802299082439566809351398821 : Int) * 25974322466490669872455205519360000 * 20292439426945835837855629312 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G026082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G026082Y * q11EdgeS005G026082P04AtanValue.lo)) = N3.frac (3936918802299082439566809351398821) (25974322466490669872455205519360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-124816289011 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2323839544563 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P04LogValue.lo) - (1 : Rat)) = N3.frac (-2323839544563) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (25974322466490669872455205519360000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-7437191250303202204661 : Int) * (-2323839544563 : Int) * (25974322466490669872455205519360000 : Int) = (17282839127932521946939915755808143 : Int) * 11811754332707400805000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G026082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P04LogValue.lo) - (1 : Rat))) = N3.frac (17282839127932521946939915755808143) (25974322466490669872455205519360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (317069366046028684966494208 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (1664134848745000000 : Int) * (-6265417891 : Int) * (317069366046028684966494208 : Int) = (-162914066474429717137421875 : Int) * 2362350866541480161 * 8589934592 := by decide +kernel
  have hBridge72 : (q11EdgeS005G026082Y * q11EdgeS005G026082P04AtanValue.hi) = N3.frac (-162914066474429717137421875) (317069366046028684966494208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (25974322466490669872455205519360000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (317069366046028684966494208 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (25974322466490669872455205519360000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((17282839127932521946939915755808143 : Int) * 317069366046028684966494208 + (-162914066474429717137421875 : Int) * 25974322466490669872455205519360000) * (25974322466490669872455205519360000 : Int) = (3936918802347239519042315755808143 : Int) * 25974322466490669872455205519360000 * 317069366046028684966494208 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G026082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G026082Y * q11EdgeS005G026082P04AtanValue.hi)) = N3.frac (3936918802347239519042315755808143) (25974322466490669872455205519360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (25974322466490669872455205519360000 : Nat) := by decide +kernel
  have hInt79 : (166652585695 : Int) * 25974322466490669872455205519360000 ≤ (3936918802299082439566809351398821 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (3936918802299082439566809351398821 : Int) * 1099511627776 < ((166652585695 : Int)+1) * 25974322466490669872455205519360000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G026082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G026082Y * q11EdgeS005G026082P04AtanValue.lo))) = N3.frac (166652585695) 1099511627776 := root129_rdn_cert (166652585695 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (25974322466490669872455205519360000 : Nat) := by decide +kernel
  have hInt83 : ((166652585698 : Int)-1) * 25974322466490669872455205519360000 < (3936918802347239519042315755808143 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (3936918802347239519042315755808143 : Int) * 1099511627776 ≤ (166652585698 : Int) * 25974322466490669872455205519360000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G026082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G026082Y * q11EdgeS005G026082P04AtanValue.hi))) = N3.frac (166652585698) 1099511627776 := root129_rup_cert (166652585698 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G026082P04.g.lo = N3.frac (166652585695) (1099511627776) := by simp only [q11EdgeS005G026082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (166652585695 : Int) * 1099511627776 = (166652585695 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G026082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G026082Y * q11EdgeS005G026082P04AtanValue.lo))) = q11EdgeS005G026082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G026082P04.g.hi = N3.frac (83326292849) (549755813888) := by simp only [q11EdgeS005G026082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (166652585698 : Int) * 549755813888 = (83326292849 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G026082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G026082Y * q11EdgeS005G026082P04AtanValue.hi))) = q11EdgeS005G026082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G026082P04.l.lo = N3.frac (-124816289011) (2199023255552) := by simp only [q11EdgeS005G026082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-124816289011 : Int) * 2199023255552 = (-124816289011 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P04LogValue.lo) = q11EdgeS005G026082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G026082P04.l.hi = N3.frac (-124816289009) (2199023255552) := by simp only [q11EdgeS005G026082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-124816289009 : Int) * 2199023255552 = (-124816289009 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P04LogValue.hi) = q11EdgeS005G026082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G026082P04.a.lo = N3.frac (-400986745025) (549755813888) := by simp only [q11EdgeS005G026082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-400986745025 : Int) * 549755813888 = (-400986745025 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G026082P04AtanValue.lo = q11EdgeS005G026082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G026082P04.a.hi = N3.frac (-6265417891) (8589934592) := by simp only [q11EdgeS005G026082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-6265417891 : Int) * 8589934592 = (-6265417891 : Int) * 8589934592 := by decide +kernel
  have hBridge115 : q11EdgeS005G026082P04AtanValue.hi = q11EdgeS005G026082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G026082P04_exact : edge (q11EdgeS005G026082X - pinnedEdge 4) q11EdgeS005G026082Y = q11EdgeS005G026082P04 := by
  rw [q11EdgeS005G026082P04U_exact]
  exact q11EdgeS005G026082P04AtU_exact

end Li2Lean.P0.Q11Data
end
