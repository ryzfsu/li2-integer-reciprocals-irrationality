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

def q11EdgeS005G026082F01U : Rat := ((19139255998288449606589 : Rat) / 11811754332707400805000)
def q11EdgeS005G026082F01LogArgument : Rat := ((435544740038208998432017345317185348872214921 : Rat) / 139517540416232055270338490418914648025000000)
def q11EdgeS005G026082F01AtanArgument : Rat := ((19139255998288449606589 : Rat) / 8320674243725000000000)
theorem q11EdgeS005G026082F01U_exact : q11EdgeS005G026082X + frequencyEdge 1 = q11EdgeS005G026082F01U := by
  have hBridge1 : q11EdgeS005G026082X = N3.frac (1421624499227348399089) (11811754332707400805000) := by simp only [q11EdgeS005G026082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1421624499227348399089 : Int) * 2 + (3 : Int) * 11811754332707400805000) * (11811754332707400805000 : Int) = (19139255998288449606589 : Int) * 11811754332707400805000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G026082X + frequencyEdge 1) = N3.frac (19139255998288449606589) (11811754332707400805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G026082F01U = N3.frac (19139255998288449606589) (11811754332707400805000) := by simp only [q11EdgeS005G026082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (19139255998288449606589 : Int) * 11811754332707400805000 = (19139255998288449606589 : Int) * 11811754332707400805000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G026082X + frequencyEdge 1) = q11EdgeS005G026082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G026082F01LogArgument_exact : q11EdgeS005G026082F01U ^ 2 + q11EdgeS005G026082Y ^ 2 = q11EdgeS005G026082F01LogArgument := by
  have hBridge1 : q11EdgeS005G026082F01U = N3.frac (19139255998288449606589) (11811754332707400805000) := by simp only [q11EdgeS005G026082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (139517540416232055270338490418914648025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (19139255998288449606589 : Int) * (19139255998288449606589 : Int) * (139517540416232055270338490418914648025000000 : Int) = (366311120168020397730141720317185348872214921 : Int) * 11811754332707400805000 * 11811754332707400805000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082F01U * q11EdgeS005G026082F01U) = N3.frac (366311120168020397730141720317185348872214921) (139517540416232055270338490418914648025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082F01U ^ 2) = (q11EdgeS005G026082F01U * q11EdgeS005G026082F01U) := pow_two q11EdgeS005G026082F01U
  have hBridge8 : (q11EdgeS005G026082F01U ^ 2) = N3.frac (366311120168020397730141720317185348872214921) (139517540416232055270338490418914648025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((366311120168020397730141720317185348872214921 : Int) * 5580701616649282210813539616756585921 + (2769344794807544028075025000000000000 : Int) * 139517540416232055270338490418914648025000000) * (139517540416232055270338490418914648025000000 : Int) = (435544740038208998432017345317185348872214921 : Int) * 139517540416232055270338490418914648025000000 * 5580701616649282210813539616756585921 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G026082F01U ^ 2) + (q11EdgeS005G026082Y ^ 2)) = N3.frac (435544740038208998432017345317185348872214921) (139517540416232055270338490418914648025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G026082F01LogArgument = N3.frac (435544740038208998432017345317185348872214921) (139517540416232055270338490418914648025000000) := by simp only [q11EdgeS005G026082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (139517540416232055270338490418914648025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (139517540416232055270338490418914648025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (435544740038208998432017345317185348872214921 : Int) * 139517540416232055270338490418914648025000000 = (435544740038208998432017345317185348872214921 : Int) * 139517540416232055270338490418914648025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G026082F01U ^ 2) + (q11EdgeS005G026082Y ^ 2)) = q11EdgeS005G026082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G026082F01AtanArgument_exact : q11EdgeS005G026082F01U / q11EdgeS005G026082Y = q11EdgeS005G026082F01AtanArgument := by
  have hBridge1 : q11EdgeS005G026082F01U = N3.frac (19139255998288449606589) (11811754332707400805000) := by simp only [q11EdgeS005G026082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082Y = N3.frac (1664134848745000000) (2362350866541480161) := by simp only [q11EdgeS005G026082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1664134848745000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (19139255998288449606589 : Int) * 2362350866541480161 * (8320674243725000000000 : Int) = (19139255998288449606589 : Int) * 11811754332707400805000 * (1664134848745000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082F01U / q11EdgeS005G026082Y) = N3.frac (19139255998288449606589) (8320674243725000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G026082F01AtanArgument = N3.frac (19139255998288449606589) (8320674243725000000000) := by simp only [q11EdgeS005G026082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (19139255998288449606589 : Int) * 8320674243725000000000 = (19139255998288449606589 : Int) * 8320674243725000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G026082F01U / q11EdgeS005G026082Y) = q11EdgeS005G026082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G026082F01LogK : Int := 2
def q11EdgeS005G026082F01LogDown : Rat := ((858111647933 : Rat) / 1099511627776)
def q11EdgeS005G026082F01LogUp : Rat := ((429055823967 : Rat) / 549755813888)
def q11EdgeS005G026082F01LogY : Rat := ((-241399979843 : Rat) / 1957623275709)
theorem q11EdgeS005G026082F01LogK_exact : logRed q11EdgeS005G026082F01LogArgument = q11EdgeS005G026082F01LogK := by
  have hBridge1 : q11EdgeS005G026082F01LogArgument = N3.frac (435544740038208998432017345317185348872214921) (139517540416232055270338490418914648025000000) := by simp only [q11EdgeS005G026082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (139517540416232055270338490418914648025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-52040379175401817664947958936603300542336519 : Int) * 435544740038208998432017345317185348872214921 + (162459238829895273102576147138456177567341283 : Int) * 139517540416232055270338490418914648025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G026082F01LogArgument.num = (435544740038208998432017345317185348872214921 : Int) ∧ q11EdgeS005G026082F01LogArgument.den = (139517540416232055270338490418914648025000000 : Nat) := N3.canonical hInt2 (-52040379175401817664947958936603300542336519) (162459238829895273102576147138456177567341283) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 435544740038208998432017345317185348872214921 := by decide +kernel
  have hInt6 : (435544740038208998432017345317185348872214921 : Nat) < 2 ^ (148 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 435544740038208998432017345317185348872214921 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 146 ≤ 139517540416232055270338490418914648025000000 := by decide +kernel
  have hInt9 : (139517540416232055270338490418914648025000000 : Nat) < 2 ^ (146 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 139517540416232055270338490418914648025000000 = 146 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (139517540416232055270338490418914648025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (558070161664928221081353961675658592100000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (435544740038208998432017345317185348872214921 : Int) * 1 * (558070161664928221081353961675658592100000000 : Int) = (435544740038208998432017345317185348872214921 : Int) * 139517540416232055270338490418914648025000000 * (4 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G026082F01LogArgument / pow2z (2 : Int)) = N3.frac (435544740038208998432017345317185348872214921) (558070161664928221081353961675658592100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (558070161664928221081353961675658592100000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (435544740038208998432017345317185348872214921 : Int) * 3 ≤ (4 : Int) * 558070161664928221081353961675658592100000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G026082F01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (558070161664928221081353961675658592100000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 558070161664928221081353961675658592100000000 ≤ (435544740038208998432017345317185348872214921 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G026082F01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 146 = 2 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G026082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G026082F01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 435544740038208998432017345317185348872214921 : Int) - (Nat.log2 139517540416232055270338490418914648025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G026082F01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS005G026082F01LogDown_exact : rdn (q11EdgeS005G026082F01LogArgument / pow2z q11EdgeS005G026082F01LogK) = q11EdgeS005G026082F01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G026082F01LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G026082F01LogK]
  have hBridge8 : pow2z q11EdgeS005G026082F01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082F01LogArgument = N3.frac (435544740038208998432017345317185348872214921) (139517540416232055270338490418914648025000000) := by simp only [q11EdgeS005G026082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (139517540416232055270338490418914648025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (558070161664928221081353961675658592100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (435544740038208998432017345317185348872214921 : Int) * 1 * (558070161664928221081353961675658592100000000 : Int) = (435544740038208998432017345317185348872214921 : Int) * 139517540416232055270338490418914648025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082F01LogArgument / pow2z q11EdgeS005G026082F01LogK) = N3.frac (435544740038208998432017345317185348872214921) (558070161664928221081353961675658592100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (558070161664928221081353961675658592100000000 : Nat) := by decide +kernel
  have hInt17 : (858111647933 : Int) * 558070161664928221081353961675658592100000000 ≤ (435544740038208998432017345317185348872214921 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (435544740038208998432017345317185348872214921 : Int) * 1099511627776 < ((858111647933 : Int)+1) * 558070161664928221081353961675658592100000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G026082F01LogArgument / pow2z q11EdgeS005G026082F01LogK)) = N3.frac (858111647933) 1099511627776 := root129_rdn_cert (858111647933 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G026082F01LogDown = N3.frac (858111647933) (1099511627776) := by simp only [q11EdgeS005G026082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (858111647933 : Int) * 1099511627776 = (858111647933 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G026082F01LogArgument / pow2z q11EdgeS005G026082F01LogK)) = q11EdgeS005G026082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G026082F01LogUp_exact : rup (q11EdgeS005G026082F01LogArgument / pow2z q11EdgeS005G026082F01LogK) = q11EdgeS005G026082F01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G026082F01LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G026082F01LogK]
  have hBridge8 : pow2z q11EdgeS005G026082F01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082F01LogArgument = N3.frac (435544740038208998432017345317185348872214921) (139517540416232055270338490418914648025000000) := by simp only [q11EdgeS005G026082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (139517540416232055270338490418914648025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (558070161664928221081353961675658592100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (435544740038208998432017345317185348872214921 : Int) * 1 * (558070161664928221081353961675658592100000000 : Int) = (435544740038208998432017345317185348872214921 : Int) * 139517540416232055270338490418914648025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082F01LogArgument / pow2z q11EdgeS005G026082F01LogK) = N3.frac (435544740038208998432017345317185348872214921) (558070161664928221081353961675658592100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (558070161664928221081353961675658592100000000 : Nat) := by decide +kernel
  have hInt17 : ((858111647934 : Int)-1) * 558070161664928221081353961675658592100000000 < (435544740038208998432017345317185348872214921 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (435544740038208998432017345317185348872214921 : Int) * 1099511627776 ≤ (858111647934 : Int) * 558070161664928221081353961675658592100000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G026082F01LogArgument / pow2z q11EdgeS005G026082F01LogK)) = N3.frac (858111647934) 1099511627776 := root129_rup_cert (858111647934 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G026082F01LogUp = N3.frac (429055823967) (549755813888) := by simp only [q11EdgeS005G026082F01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (858111647934 : Int) * 549755813888 = (429055823967 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G026082F01LogArgument / pow2z q11EdgeS005G026082F01LogK)) = q11EdgeS005G026082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G026082F01LogY_exact : logCoordinate q11EdgeS005G026082F01LogDown = q11EdgeS005G026082F01LogY := by
  have hBridge1 : q11EdgeS005G026082F01LogDown = N3.frac (858111647933) (1099511627776) := by simp only [q11EdgeS005G026082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((858111647933 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-241399979843 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G026082F01LogDown - (1 : Rat)) = N3.frac (-241399979843) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((858111647933 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1957623275709 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G026082F01LogDown + (1 : Rat)) = N3.frac (1957623275709) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1957623275709 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1957623275709 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-241399979843 : Int) * 1099511627776 * (1957623275709 : Int) = (-241399979843 : Int) * 1099511627776 * (1957623275709 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G026082F01LogDown - (1 : Rat)) / (q11EdgeS005G026082F01LogDown + (1 : Rat))) = N3.frac (-241399979843) (1957623275709) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G026082F01LogDown = ((q11EdgeS005G026082F01LogDown - (1 : Rat)) / (q11EdgeS005G026082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G026082F01LogDown = N3.frac (-241399979843) (1957623275709) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G026082F01LogY = N3.frac (-241399979843) (1957623275709) := by simp only [q11EdgeS005G026082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1957623275709 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1957623275709 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-241399979843 : Int) * 1957623275709 = (-241399979843 : Int) * 1957623275709 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G026082F01LogDown = q11EdgeS005G026082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G026082F01LogH0 : Rat := ((29078713370098587937943373308793771558843590445928500813040621525165895628076347305066483369816648189232989218289355405584452 : Rat) / 28930720177451609220720898068324579468047241353887317236298429356189868484602448773033202674525627600139897250638592655259035)
def q11EdgeS005G026082F01LogH1 : Rat := ((2539611472465018633657411942081496420458361646069131933406690907389997450638147597489598044372928033 : Rat) / 7549201276548110220974090190569756182120804943837009372594939893358595257616086379427692752429759235)
def q11EdgeS005G026082F01LogH2 : Rat := ((398309138854583585519867738807292139595901442179123234600639163562554772512 : Rat) / 1969893579014792281204640158067200773552039982263478464657428527927915803435)
def q11EdgeS005G026082F01LogH3 : Rat := ((14862294495893044635764008133740606473356163092885 : Rat) / 102805066933334342872999715211619359139326526614327)
def q11EdgeS005G026082F01LogH4 : Rat := ((431107508464523201825468 : Rat) / 3832288889597635429452681)
def q11EdgeS005G026082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G026082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G026082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G026082F01LogP1 : Rat := ((58273950268200806304649 : Rat) / 3832288889597635429452681)
def q11EdgeS005G026082F01LogP2 : Rat := ((3395853279860740825045273689563850786999013201 : Rat) / 14686438133333477553285673601659908448475218087761)
def q11EdgeS005G026082F01LogP3 : Rat := ((197889785148711405552584589612501584209877299113221190121302378671449 : Rat) / 56282673686136922320132575944777164958629713778956527561640815083654737241)
def q11EdgeS005G026082F01LogP4 : Rat := ((11531819498340950947939190732215280000608674436883855883293186493937343532214479347772266401 : Rat) / 215691465044231720599259719730564462346308712681057410645569711238817007360459610840791221497993121)
def q11EdgeS005G026082F01LogP5 : Rat := ((672004675948188946107376989163403974698064642758827785019511319897684423100785579818441759327039022014392392798249 : Rat) / 826592005070045977734882801952130841944206895825351921037097981605424813845784250658091504986446502861139921446816933007401)
def q11EdgeS005G026082F01LogP6 : Rat := ((39160367066203161165812623406887630333500788178162193718648122589413454788645927743846257714650545238593948413240416679971605262287759601 : Rat) / 3167739357260169535124722348038763150313387479648626475418763977924892206344879062049290733144862537783639346326706010525898626290297892860752292081)
theorem q11EdgeS005G026082F01LogH6_exact : hsum (q11EdgeS005G026082F01LogY ^ 2) 6 0 = q11EdgeS005G026082F01LogH6 := by
  have hBridge1 : q11EdgeS005G026082F01LogY = N3.frac (-241399979843) (1957623275709) := by simp only [q11EdgeS005G026082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1957623275709 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1957623275709 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3832288889597635429452681 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-241399979843 : Int) * (-241399979843 : Int) * (3832288889597635429452681 : Int) = (58273950268200806304649 : Int) * 1957623275709 * 1957623275709 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082F01LogY * q11EdgeS005G026082F01LogY) = N3.frac (58273950268200806304649) (3832288889597635429452681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082F01LogY ^ 2) = (q11EdgeS005G026082F01LogY * q11EdgeS005G026082F01LogY) := pow_two q11EdgeS005G026082F01LogY
  have hBridge8 : (q11EdgeS005G026082F01LogY ^ 2) = N3.frac (58273950268200806304649) (3832288889597635429452681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082F01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G026082F01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G026082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G026082F01LogH5_exact : hsum (q11EdgeS005G026082F01LogY ^ 2) 5 1 = q11EdgeS005G026082F01LogH5 := by
  have hBridge1 : q11EdgeS005G026082F01LogY = N3.frac (-241399979843) (1957623275709) := by simp only [q11EdgeS005G026082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1957623275709 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1957623275709 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3832288889597635429452681 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-241399979843 : Int) * (-241399979843 : Int) * (3832288889597635429452681 : Int) = (58273950268200806304649 : Int) * 1957623275709 * 1957623275709 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082F01LogY * q11EdgeS005G026082F01LogY) = N3.frac (58273950268200806304649) (3832288889597635429452681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082F01LogY ^ 2) = (q11EdgeS005G026082F01LogY * q11EdgeS005G026082F01LogY) := pow_two q11EdgeS005G026082F01LogY
  have hBridge8 : (q11EdgeS005G026082F01LogY ^ 2) = N3.frac (58273950268200806304649) (3832288889597635429452681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082F01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G026082F01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G026082F01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G026082F01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3832288889597635429452681 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (58273950268200806304649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3832288889597635429452681 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G026082F01LogY ^ 2) * q11EdgeS005G026082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G026082F01LogY ^ 2) * q11EdgeS005G026082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G026082F01LogY ^ 2) * q11EdgeS005G026082F01LogH6)) = q11EdgeS005G026082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G026082F01LogY ^ 2) 5 0 q11EdgeS005G026082F01LogH6 q11EdgeS005G026082F01LogH5 q11EdgeS005G026082F01LogH6_exact hBridge32
theorem q11EdgeS005G026082F01LogH4_exact : hsum (q11EdgeS005G026082F01LogY ^ 2) 4 2 = q11EdgeS005G026082F01LogH4 := by
  have hBridge1 : q11EdgeS005G026082F01LogY = N3.frac (-241399979843) (1957623275709) := by simp only [q11EdgeS005G026082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1957623275709 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1957623275709 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3832288889597635429452681 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-241399979843 : Int) * (-241399979843 : Int) * (3832288889597635429452681 : Int) = (58273950268200806304649 : Int) * 1957623275709 * 1957623275709 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082F01LogY * q11EdgeS005G026082F01LogY) = N3.frac (58273950268200806304649) (3832288889597635429452681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082F01LogY ^ 2) = (q11EdgeS005G026082F01LogY * q11EdgeS005G026082F01LogY) := pow_two q11EdgeS005G026082F01LogY
  have hBridge8 : (q11EdgeS005G026082F01LogY ^ 2) = N3.frac (58273950268200806304649) (3832288889597635429452681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082F01LogH4 = N3.frac (431107508464523201825468) (3832288889597635429452681) := by simp only [q11EdgeS005G026082F01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G026082F01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G026082F01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3832288889597635429452681 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3832288889597635429452681 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (58273950268200806304649 : Int) * (1 : Int) * (3832288889597635429452681 : Int) = (5297631842563709664059 : Int) * 3832288889597635429452681 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G026082F01LogY ^ 2) * q11EdgeS005G026082F01LogH5) = N3.frac (5297631842563709664059) (3832288889597635429452681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3832288889597635429452681 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3832288889597635429452681 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3832288889597635429452681 + (5297631842563709664059 : Int) * 9) * (3832288889597635429452681 : Int) = (431107508464523201825468 : Int) * 9 * 3832288889597635429452681 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G026082F01LogY ^ 2) * q11EdgeS005G026082F01LogH5)) = N3.frac (431107508464523201825468) (3832288889597635429452681) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3832288889597635429452681 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3832288889597635429452681 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (431107508464523201825468 : Int) * 3832288889597635429452681 = (431107508464523201825468 : Int) * 3832288889597635429452681 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G026082F01LogY ^ 2) * q11EdgeS005G026082F01LogH5)) = q11EdgeS005G026082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G026082F01LogY ^ 2) 4 1 q11EdgeS005G026082F01LogH5 q11EdgeS005G026082F01LogH4 q11EdgeS005G026082F01LogH5_exact hBridge32
theorem q11EdgeS005G026082F01LogH3_exact : hsum (q11EdgeS005G026082F01LogY ^ 2) 3 3 = q11EdgeS005G026082F01LogH3 := by
  have hBridge1 : q11EdgeS005G026082F01LogY = N3.frac (-241399979843) (1957623275709) := by simp only [q11EdgeS005G026082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1957623275709 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1957623275709 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3832288889597635429452681 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-241399979843 : Int) * (-241399979843 : Int) * (3832288889597635429452681 : Int) = (58273950268200806304649 : Int) * 1957623275709 * 1957623275709 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082F01LogY * q11EdgeS005G026082F01LogY) = N3.frac (58273950268200806304649) (3832288889597635429452681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082F01LogY ^ 2) = (q11EdgeS005G026082F01LogY * q11EdgeS005G026082F01LogY) := pow_two q11EdgeS005G026082F01LogY
  have hBridge8 : (q11EdgeS005G026082F01LogY ^ 2) = N3.frac (58273950268200806304649) (3832288889597635429452681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082F01LogH3 = N3.frac (14862294495893044635764008133740606473356163092885) (102805066933334342872999715211619359139326526614327) := by simp only [q11EdgeS005G026082F01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G026082F01LogH4 = N3.frac (431107508464523201825468) (3832288889597635429452681) := by simp only [q11EdgeS005G026082F01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3832288889597635429452681 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3832288889597635429452681 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (14686438133333477553285673601659908448475218087761 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (58273950268200806304649 : Int) * (431107508464523201825468 : Int) * (14686438133333477553285673601659908448475218087761 : Int) = (25122337508509583211190647440099717840135000732 : Int) * 3832288889597635429452681 * 3832288889597635429452681 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G026082F01LogY ^ 2) * q11EdgeS005G026082F01LogH4) = N3.frac (25122337508509583211190647440099717840135000732) (14686438133333477553285673601659908448475218087761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (14686438133333477553285673601659908448475218087761 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (102805066933334342872999715211619359139326526614327 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 14686438133333477553285673601659908448475218087761 + (25122337508509583211190647440099717840135000732 : Int) * 7) * (102805066933334342872999715211619359139326526614327 : Int) = (14862294495893044635764008133740606473356163092885 : Int) * 7 * 14686438133333477553285673601659908448475218087761 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G026082F01LogY ^ 2) * q11EdgeS005G026082F01LogH4)) = N3.frac (14862294495893044635764008133740606473356163092885) (102805066933334342872999715211619359139326526614327) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (102805066933334342872999715211619359139326526614327 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (102805066933334342872999715211619359139326526614327 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (14862294495893044635764008133740606473356163092885 : Int) * 102805066933334342872999715211619359139326526614327 = (14862294495893044635764008133740606473356163092885 : Int) * 102805066933334342872999715211619359139326526614327 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G026082F01LogY ^ 2) * q11EdgeS005G026082F01LogH4)) = q11EdgeS005G026082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G026082F01LogY ^ 2) 3 2 q11EdgeS005G026082F01LogH4 q11EdgeS005G026082F01LogH3 q11EdgeS005G026082F01LogH4_exact hBridge32
theorem q11EdgeS005G026082F01LogH2_exact : hsum (q11EdgeS005G026082F01LogY ^ 2) 2 4 = q11EdgeS005G026082F01LogH2 := by
  have hBridge1 : q11EdgeS005G026082F01LogY = N3.frac (-241399979843) (1957623275709) := by simp only [q11EdgeS005G026082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1957623275709 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1957623275709 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3832288889597635429452681 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-241399979843 : Int) * (-241399979843 : Int) * (3832288889597635429452681 : Int) = (58273950268200806304649 : Int) * 1957623275709 * 1957623275709 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082F01LogY * q11EdgeS005G026082F01LogY) = N3.frac (58273950268200806304649) (3832288889597635429452681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082F01LogY ^ 2) = (q11EdgeS005G026082F01LogY * q11EdgeS005G026082F01LogY) := pow_two q11EdgeS005G026082F01LogY
  have hBridge8 : (q11EdgeS005G026082F01LogY ^ 2) = N3.frac (58273950268200806304649) (3832288889597635429452681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082F01LogH2 = N3.frac (398309138854583585519867738807292139595901442179123234600639163562554772512) (1969893579014792281204640158067200773552039982263478464657428527927915803435) := by simp only [q11EdgeS005G026082F01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G026082F01LogH3 = N3.frac (14862294495893044635764008133740606473356163092885) (102805066933334342872999715211619359139326526614327) := by simp only [q11EdgeS005G026082F01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3832288889597635429452681 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (102805066933334342872999715211619359139326526614327 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (393978715802958456240928031613440154710407996452695692931485705585583160687 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (58273950268200806304649 : Int) * (14862294495893044635764008133740606473356163092885 : Int) * (393978715802958456240928031613440154710407996452695692931485705585583160687 : Int) = (866084610325025855787941438770396977098689145285508333830691595394322365 : Int) * 3832288889597635429452681 * 102805066933334342872999715211619359139326526614327 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G026082F01LogY ^ 2) * q11EdgeS005G026082F01LogH3) = N3.frac (866084610325025855787941438770396977098689145285508333830691595394322365) (393978715802958456240928031613440154710407996452695692931485705585583160687) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (393978715802958456240928031613440154710407996452695692931485705585583160687 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1969893579014792281204640158067200773552039982263478464657428527927915803435 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 393978715802958456240928031613440154710407996452695692931485705585583160687 + (866084610325025855787941438770396977098689145285508333830691595394322365 : Int) * 5) * (1969893579014792281204640158067200773552039982263478464657428527927915803435 : Int) = (398309138854583585519867738807292139595901442179123234600639163562554772512 : Int) * 5 * 393978715802958456240928031613440154710407996452695692931485705585583160687 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G026082F01LogY ^ 2) * q11EdgeS005G026082F01LogH3)) = N3.frac (398309138854583585519867738807292139595901442179123234600639163562554772512) (1969893579014792281204640158067200773552039982263478464657428527927915803435) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1969893579014792281204640158067200773552039982263478464657428527927915803435 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1969893579014792281204640158067200773552039982263478464657428527927915803435 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (398309138854583585519867738807292139595901442179123234600639163562554772512 : Int) * 1969893579014792281204640158067200773552039982263478464657428527927915803435 = (398309138854583585519867738807292139595901442179123234600639163562554772512 : Int) * 1969893579014792281204640158067200773552039982263478464657428527927915803435 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G026082F01LogY ^ 2) * q11EdgeS005G026082F01LogH3)) = q11EdgeS005G026082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G026082F01LogY ^ 2) 2 3 q11EdgeS005G026082F01LogH3 q11EdgeS005G026082F01LogH2 q11EdgeS005G026082F01LogH3_exact hBridge32
theorem q11EdgeS005G026082F01LogH1_exact : hsum (q11EdgeS005G026082F01LogY ^ 2) 1 5 = q11EdgeS005G026082F01LogH1 := by
  have hBridge1 : q11EdgeS005G026082F01LogY = N3.frac (-241399979843) (1957623275709) := by simp only [q11EdgeS005G026082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1957623275709 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1957623275709 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3832288889597635429452681 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-241399979843 : Int) * (-241399979843 : Int) * (3832288889597635429452681 : Int) = (58273950268200806304649 : Int) * 1957623275709 * 1957623275709 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082F01LogY * q11EdgeS005G026082F01LogY) = N3.frac (58273950268200806304649) (3832288889597635429452681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082F01LogY ^ 2) = (q11EdgeS005G026082F01LogY * q11EdgeS005G026082F01LogY) := pow_two q11EdgeS005G026082F01LogY
  have hBridge8 : (q11EdgeS005G026082F01LogY ^ 2) = N3.frac (58273950268200806304649) (3832288889597635429452681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082F01LogH1 = N3.frac (2539611472465018633657411942081496420458361646069131933406690907389997450638147597489598044372928033) (7549201276548110220974090190569756182120804943837009372594939893358595257616086379427692752429759235) := by simp only [q11EdgeS005G026082F01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G026082F01LogH2 = N3.frac (398309138854583585519867738807292139595901442179123234600639163562554772512) (1969893579014792281204640158067200773552039982263478464657428527927915803435) := by simp only [q11EdgeS005G026082F01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3832288889597635429452681 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1969893579014792281204640158067200773552039982263478464657428527927915803435 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7549201276548110220974090190569756182120804943837009372594939893358595257616086379427692752429759235 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (58273950268200806304649 : Int) * (398309138854583585519867738807292139595901442179123234600639163562554772512 : Int) * (7549201276548110220974090190569756182120804943837009372594939893358595257616086379427692752429759235 : Int) = (23211046948981893332715211891577693084759998123462142541710942937132364766118804347033793563008288 : Int) * 3832288889597635429452681 * 1969893579014792281204640158067200773552039982263478464657428527927915803435 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G026082F01LogY ^ 2) * q11EdgeS005G026082F01LogH2) = N3.frac (23211046948981893332715211891577693084759998123462142541710942937132364766118804347033793563008288) (7549201276548110220974090190569756182120804943837009372594939893358595257616086379427692752429759235) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (7549201276548110220974090190569756182120804943837009372594939893358595257616086379427692752429759235 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (7549201276548110220974090190569756182120804943837009372594939893358595257616086379427692752429759235 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 7549201276548110220974090190569756182120804943837009372594939893358595257616086379427692752429759235 + (23211046948981893332715211891577693084759998123462142541710942937132364766118804347033793563008288 : Int) * 3) * (7549201276548110220974090190569756182120804943837009372594939893358595257616086379427692752429759235 : Int) = (2539611472465018633657411942081496420458361646069131933406690907389997450638147597489598044372928033 : Int) * 3 * 7549201276548110220974090190569756182120804943837009372594939893358595257616086379427692752429759235 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G026082F01LogY ^ 2) * q11EdgeS005G026082F01LogH2)) = N3.frac (2539611472465018633657411942081496420458361646069131933406690907389997450638147597489598044372928033) (7549201276548110220974090190569756182120804943837009372594939893358595257616086379427692752429759235) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7549201276548110220974090190569756182120804943837009372594939893358595257616086379427692752429759235 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (7549201276548110220974090190569756182120804943837009372594939893358595257616086379427692752429759235 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2539611472465018633657411942081496420458361646069131933406690907389997450638147597489598044372928033 : Int) * 7549201276548110220974090190569756182120804943837009372594939893358595257616086379427692752429759235 = (2539611472465018633657411942081496420458361646069131933406690907389997450638147597489598044372928033 : Int) * 7549201276548110220974090190569756182120804943837009372594939893358595257616086379427692752429759235 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G026082F01LogY ^ 2) * q11EdgeS005G026082F01LogH2)) = q11EdgeS005G026082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G026082F01LogY ^ 2) 1 4 q11EdgeS005G026082F01LogH2 q11EdgeS005G026082F01LogH1 q11EdgeS005G026082F01LogH2_exact hBridge32
theorem q11EdgeS005G026082F01LogH0_exact : hsum (q11EdgeS005G026082F01LogY ^ 2) 0 6 = q11EdgeS005G026082F01LogH0 := by
  have hBridge1 : q11EdgeS005G026082F01LogY = N3.frac (-241399979843) (1957623275709) := by simp only [q11EdgeS005G026082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1957623275709 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1957623275709 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3832288889597635429452681 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-241399979843 : Int) * (-241399979843 : Int) * (3832288889597635429452681 : Int) = (58273950268200806304649 : Int) * 1957623275709 * 1957623275709 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082F01LogY * q11EdgeS005G026082F01LogY) = N3.frac (58273950268200806304649) (3832288889597635429452681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082F01LogY ^ 2) = (q11EdgeS005G026082F01LogY * q11EdgeS005G026082F01LogY) := pow_two q11EdgeS005G026082F01LogY
  have hBridge8 : (q11EdgeS005G026082F01LogY ^ 2) = N3.frac (58273950268200806304649) (3832288889597635429452681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082F01LogH0 = N3.frac (29078713370098587937943373308793771558843590445928500813040621525165895628076347305066483369816648189232989218289355405584452) (28930720177451609220720898068324579468047241353887317236298429356189868484602448773033202674525627600139897250638592655259035) := by simp only [q11EdgeS005G026082F01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G026082F01LogH1 = N3.frac (2539611472465018633657411942081496420458361646069131933406690907389997450638147597489598044372928033) (7549201276548110220974090190569756182120804943837009372594939893358595257616086379427692752429759235) := by simp only [q11EdgeS005G026082F01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3832288889597635429452681 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (7549201276548110220974090190569756182120804943837009372594939893358595257616086379427692752429759235 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (28930720177451609220720898068324579468047241353887317236298429356189868484602448773033202674525627600139897250638592655259035 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (58273950268200806304649 : Int) * (2539611472465018633657411942081496420458361646069131933406690907389997450638147597489598044372928033 : Int) * (28930720177451609220720898068324579468047241353887317236298429356189868484602448773033202674525627600139897250638592655259035 : Int) = (147993192646978717222475240469192090796349092041183576742192168976027143473898532033280695291020589093091967650762750325417 : Int) * 3832288889597635429452681 * 7549201276548110220974090190569756182120804943837009372594939893358595257616086379427692752429759235 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G026082F01LogY ^ 2) * q11EdgeS005G026082F01LogH1) = N3.frac (147993192646978717222475240469192090796349092041183576742192168976027143473898532033280695291020589093091967650762750325417) (28930720177451609220720898068324579468047241353887317236298429356189868484602448773033202674525627600139897250638592655259035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (28930720177451609220720898068324579468047241353887317236298429356189868484602448773033202674525627600139897250638592655259035 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (28930720177451609220720898068324579468047241353887317236298429356189868484602448773033202674525627600139897250638592655259035 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 28930720177451609220720898068324579468047241353887317236298429356189868484602448773033202674525627600139897250638592655259035 + (147993192646978717222475240469192090796349092041183576742192168976027143473898532033280695291020589093091967650762750325417 : Int) * 1) * (28930720177451609220720898068324579468047241353887317236298429356189868484602448773033202674525627600139897250638592655259035 : Int) = (29078713370098587937943373308793771558843590445928500813040621525165895628076347305066483369816648189232989218289355405584452 : Int) * 1 * 28930720177451609220720898068324579468047241353887317236298429356189868484602448773033202674525627600139897250638592655259035 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G026082F01LogY ^ 2) * q11EdgeS005G026082F01LogH1)) = N3.frac (29078713370098587937943373308793771558843590445928500813040621525165895628076347305066483369816648189232989218289355405584452) (28930720177451609220720898068324579468047241353887317236298429356189868484602448773033202674525627600139897250638592655259035) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (28930720177451609220720898068324579468047241353887317236298429356189868484602448773033202674525627600139897250638592655259035 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (28930720177451609220720898068324579468047241353887317236298429356189868484602448773033202674525627600139897250638592655259035 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (29078713370098587937943373308793771558843590445928500813040621525165895628076347305066483369816648189232989218289355405584452 : Int) * 28930720177451609220720898068324579468047241353887317236298429356189868484602448773033202674525627600139897250638592655259035 = (29078713370098587937943373308793771558843590445928500813040621525165895628076347305066483369816648189232989218289355405584452 : Int) * 28930720177451609220720898068324579468047241353887317236298429356189868484602448773033202674525627600139897250638592655259035 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G026082F01LogY ^ 2) * q11EdgeS005G026082F01LogH1)) = q11EdgeS005G026082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G026082F01LogY ^ 2) 0 5 q11EdgeS005G026082F01LogH1 q11EdgeS005G026082F01LogH0 q11EdgeS005G026082F01LogH1_exact hBridge32
theorem q11EdgeS005G026082F01LogP0_exact : (q11EdgeS005G026082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G026082F01LogP0 := by
  have hBridge1 : q11EdgeS005G026082F01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G026082F01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G026082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G026082F01LogP1_exact : (q11EdgeS005G026082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G026082F01LogP1 := by
  have hBridge1 : q11EdgeS005G026082F01LogP1 = N3.frac (58273950268200806304649) (3832288889597635429452681) := by simp only [q11EdgeS005G026082F01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082F01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G026082F01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082F01LogY = N3.frac (-241399979843) (1957623275709) := by simp only [q11EdgeS005G026082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1957623275709 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1957623275709 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3832288889597635429452681 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-241399979843 : Int) * (-241399979843 : Int) * (3832288889597635429452681 : Int) = (58273950268200806304649 : Int) * 1957623275709 * 1957623275709 := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082F01LogY * q11EdgeS005G026082F01LogY) = N3.frac (58273950268200806304649) (3832288889597635429452681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082F01LogY ^ 2) = (q11EdgeS005G026082F01LogY * q11EdgeS005G026082F01LogY) := pow_two q11EdgeS005G026082F01LogY
  have hBridge10 : (q11EdgeS005G026082F01LogY ^ 2) = N3.frac (58273950268200806304649) (3832288889597635429452681) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3832288889597635429452681 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3832288889597635429452681 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (58273950268200806304649 : Int) * (3832288889597635429452681 : Int) = (58273950268200806304649 : Int) * 1 * 3832288889597635429452681 := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082F01LogP0 * (q11EdgeS005G026082F01LogY ^ 2)) = N3.frac (58273950268200806304649) (3832288889597635429452681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3832288889597635429452681 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3832288889597635429452681 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (58273950268200806304649 : Int) * 3832288889597635429452681 = (58273950268200806304649 : Int) * 3832288889597635429452681 := by decide +kernel
  have hBridge19 : (q11EdgeS005G026082F01LogP0 * (q11EdgeS005G026082F01LogY ^ 2)) = q11EdgeS005G026082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082F01LogY ^ 2) 0 q11EdgeS005G026082F01LogP0 q11EdgeS005G026082F01LogP1 q11EdgeS005G026082F01LogP0_exact hBridge19
theorem q11EdgeS005G026082F01LogP2_exact : (q11EdgeS005G026082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G026082F01LogP2 := by
  have hBridge1 : q11EdgeS005G026082F01LogP2 = N3.frac (3395853279860740825045273689563850786999013201) (14686438133333477553285673601659908448475218087761) := by simp only [q11EdgeS005G026082F01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082F01LogP1 = N3.frac (58273950268200806304649) (3832288889597635429452681) := by simp only [q11EdgeS005G026082F01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082F01LogY = N3.frac (-241399979843) (1957623275709) := by simp only [q11EdgeS005G026082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1957623275709 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1957623275709 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3832288889597635429452681 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-241399979843 : Int) * (-241399979843 : Int) * (3832288889597635429452681 : Int) = (58273950268200806304649 : Int) * 1957623275709 * 1957623275709 := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082F01LogY * q11EdgeS005G026082F01LogY) = N3.frac (58273950268200806304649) (3832288889597635429452681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082F01LogY ^ 2) = (q11EdgeS005G026082F01LogY * q11EdgeS005G026082F01LogY) := pow_two q11EdgeS005G026082F01LogY
  have hBridge10 : (q11EdgeS005G026082F01LogY ^ 2) = N3.frac (58273950268200806304649) (3832288889597635429452681) := hBridge9.trans hBridge8
  have hInt11 : (3832288889597635429452681 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3832288889597635429452681 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (14686438133333477553285673601659908448475218087761 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (58273950268200806304649 : Int) * (58273950268200806304649 : Int) * (14686438133333477553285673601659908448475218087761 : Int) = (3395853279860740825045273689563850786999013201 : Int) * 3832288889597635429452681 * 3832288889597635429452681 := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082F01LogP1 * (q11EdgeS005G026082F01LogY ^ 2)) = N3.frac (3395853279860740825045273689563850786999013201) (14686438133333477553285673601659908448475218087761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14686438133333477553285673601659908448475218087761 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (14686438133333477553285673601659908448475218087761 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3395853279860740825045273689563850786999013201 : Int) * 14686438133333477553285673601659908448475218087761 = (3395853279860740825045273689563850786999013201 : Int) * 14686438133333477553285673601659908448475218087761 := by decide +kernel
  have hBridge19 : (q11EdgeS005G026082F01LogP1 * (q11EdgeS005G026082F01LogY ^ 2)) = q11EdgeS005G026082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082F01LogY ^ 2) 1 q11EdgeS005G026082F01LogP1 q11EdgeS005G026082F01LogP2 q11EdgeS005G026082F01LogP1_exact hBridge19
theorem q11EdgeS005G026082F01LogP3_exact : (q11EdgeS005G026082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G026082F01LogP3 := by
  have hBridge1 : q11EdgeS005G026082F01LogP3 = N3.frac (197889785148711405552584589612501584209877299113221190121302378671449) (56282673686136922320132575944777164958629713778956527561640815083654737241) := by simp only [q11EdgeS005G026082F01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082F01LogP2 = N3.frac (3395853279860740825045273689563850786999013201) (14686438133333477553285673601659908448475218087761) := by simp only [q11EdgeS005G026082F01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082F01LogY = N3.frac (-241399979843) (1957623275709) := by simp only [q11EdgeS005G026082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1957623275709 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1957623275709 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3832288889597635429452681 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-241399979843 : Int) * (-241399979843 : Int) * (3832288889597635429452681 : Int) = (58273950268200806304649 : Int) * 1957623275709 * 1957623275709 := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082F01LogY * q11EdgeS005G026082F01LogY) = N3.frac (58273950268200806304649) (3832288889597635429452681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082F01LogY ^ 2) = (q11EdgeS005G026082F01LogY * q11EdgeS005G026082F01LogY) := pow_two q11EdgeS005G026082F01LogY
  have hBridge10 : (q11EdgeS005G026082F01LogY ^ 2) = N3.frac (58273950268200806304649) (3832288889597635429452681) := hBridge9.trans hBridge8
  have hInt11 : (14686438133333477553285673601659908448475218087761 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3832288889597635429452681 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (56282673686136922320132575944777164958629713778956527561640815083654737241 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3395853279860740825045273689563850786999013201 : Int) * (58273950268200806304649 : Int) * (56282673686136922320132575944777164958629713778956527561640815083654737241 : Int) = (197889785148711405552584589612501584209877299113221190121302378671449 : Int) * 14686438133333477553285673601659908448475218087761 * 3832288889597635429452681 := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082F01LogP2 * (q11EdgeS005G026082F01LogY ^ 2)) = N3.frac (197889785148711405552584589612501584209877299113221190121302378671449) (56282673686136922320132575944777164958629713778956527561640815083654737241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (56282673686136922320132575944777164958629713778956527561640815083654737241 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (56282673686136922320132575944777164958629713778956527561640815083654737241 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (197889785148711405552584589612501584209877299113221190121302378671449 : Int) * 56282673686136922320132575944777164958629713778956527561640815083654737241 = (197889785148711405552584589612501584209877299113221190121302378671449 : Int) * 56282673686136922320132575944777164958629713778956527561640815083654737241 := by decide +kernel
  have hBridge19 : (q11EdgeS005G026082F01LogP2 * (q11EdgeS005G026082F01LogY ^ 2)) = q11EdgeS005G026082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082F01LogY ^ 2) 2 q11EdgeS005G026082F01LogP2 q11EdgeS005G026082F01LogP3 q11EdgeS005G026082F01LogP2_exact hBridge19
theorem q11EdgeS005G026082F01LogP4_exact : (q11EdgeS005G026082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G026082F01LogP4 := by
  have hBridge1 : q11EdgeS005G026082F01LogP4 = N3.frac (11531819498340950947939190732215280000608674436883855883293186493937343532214479347772266401) (215691465044231720599259719730564462346308712681057410645569711238817007360459610840791221497993121) := by simp only [q11EdgeS005G026082F01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082F01LogP3 = N3.frac (197889785148711405552584589612501584209877299113221190121302378671449) (56282673686136922320132575944777164958629713778956527561640815083654737241) := by simp only [q11EdgeS005G026082F01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082F01LogY = N3.frac (-241399979843) (1957623275709) := by simp only [q11EdgeS005G026082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1957623275709 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1957623275709 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3832288889597635429452681 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-241399979843 : Int) * (-241399979843 : Int) * (3832288889597635429452681 : Int) = (58273950268200806304649 : Int) * 1957623275709 * 1957623275709 := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082F01LogY * q11EdgeS005G026082F01LogY) = N3.frac (58273950268200806304649) (3832288889597635429452681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082F01LogY ^ 2) = (q11EdgeS005G026082F01LogY * q11EdgeS005G026082F01LogY) := pow_two q11EdgeS005G026082F01LogY
  have hBridge10 : (q11EdgeS005G026082F01LogY ^ 2) = N3.frac (58273950268200806304649) (3832288889597635429452681) := hBridge9.trans hBridge8
  have hInt11 : (56282673686136922320132575944777164958629713778956527561640815083654737241 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3832288889597635429452681 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (215691465044231720599259719730564462346308712681057410645569711238817007360459610840791221497993121 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (197889785148711405552584589612501584209877299113221190121302378671449 : Int) * (58273950268200806304649 : Int) * (215691465044231720599259719730564462346308712681057410645569711238817007360459610840791221497993121 : Int) = (11531819498340950947939190732215280000608674436883855883293186493937343532214479347772266401 : Int) * 56282673686136922320132575944777164958629713778956527561640815083654737241 * 3832288889597635429452681 := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082F01LogP3 * (q11EdgeS005G026082F01LogY ^ 2)) = N3.frac (11531819498340950947939190732215280000608674436883855883293186493937343532214479347772266401) (215691465044231720599259719730564462346308712681057410645569711238817007360459610840791221497993121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (215691465044231720599259719730564462346308712681057410645569711238817007360459610840791221497993121 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (215691465044231720599259719730564462346308712681057410645569711238817007360459610840791221497993121 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (11531819498340950947939190732215280000608674436883855883293186493937343532214479347772266401 : Int) * 215691465044231720599259719730564462346308712681057410645569711238817007360459610840791221497993121 = (11531819498340950947939190732215280000608674436883855883293186493937343532214479347772266401 : Int) * 215691465044231720599259719730564462346308712681057410645569711238817007360459610840791221497993121 := by decide +kernel
  have hBridge19 : (q11EdgeS005G026082F01LogP3 * (q11EdgeS005G026082F01LogY ^ 2)) = q11EdgeS005G026082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082F01LogY ^ 2) 3 q11EdgeS005G026082F01LogP3 q11EdgeS005G026082F01LogP4 q11EdgeS005G026082F01LogP3_exact hBridge19
theorem q11EdgeS005G026082F01LogP5_exact : (q11EdgeS005G026082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G026082F01LogP5 := by
  have hBridge1 : q11EdgeS005G026082F01LogP5 = N3.frac (672004675948188946107376989163403974698064642758827785019511319897684423100785579818441759327039022014392392798249) (826592005070045977734882801952130841944206895825351921037097981605424813845784250658091504986446502861139921446816933007401) := by simp only [q11EdgeS005G026082F01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082F01LogP4 = N3.frac (11531819498340950947939190732215280000608674436883855883293186493937343532214479347772266401) (215691465044231720599259719730564462346308712681057410645569711238817007360459610840791221497993121) := by simp only [q11EdgeS005G026082F01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082F01LogY = N3.frac (-241399979843) (1957623275709) := by simp only [q11EdgeS005G026082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1957623275709 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1957623275709 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3832288889597635429452681 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-241399979843 : Int) * (-241399979843 : Int) * (3832288889597635429452681 : Int) = (58273950268200806304649 : Int) * 1957623275709 * 1957623275709 := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082F01LogY * q11EdgeS005G026082F01LogY) = N3.frac (58273950268200806304649) (3832288889597635429452681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082F01LogY ^ 2) = (q11EdgeS005G026082F01LogY * q11EdgeS005G026082F01LogY) := pow_two q11EdgeS005G026082F01LogY
  have hBridge10 : (q11EdgeS005G026082F01LogY ^ 2) = N3.frac (58273950268200806304649) (3832288889597635429452681) := hBridge9.trans hBridge8
  have hInt11 : (215691465044231720599259719730564462346308712681057410645569711238817007360459610840791221497993121 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3832288889597635429452681 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (826592005070045977734882801952130841944206895825351921037097981605424813845784250658091504986446502861139921446816933007401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11531819498340950947939190732215280000608674436883855883293186493937343532214479347772266401 : Int) * (58273950268200806304649 : Int) * (826592005070045977734882801952130841944206895825351921037097981605424813845784250658091504986446502861139921446816933007401 : Int) = (672004675948188946107376989163403974698064642758827785019511319897684423100785579818441759327039022014392392798249 : Int) * 215691465044231720599259719730564462346308712681057410645569711238817007360459610840791221497993121 * 3832288889597635429452681 := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082F01LogP4 * (q11EdgeS005G026082F01LogY ^ 2)) = N3.frac (672004675948188946107376989163403974698064642758827785019511319897684423100785579818441759327039022014392392798249) (826592005070045977734882801952130841944206895825351921037097981605424813845784250658091504986446502861139921446816933007401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (826592005070045977734882801952130841944206895825351921037097981605424813845784250658091504986446502861139921446816933007401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (826592005070045977734882801952130841944206895825351921037097981605424813845784250658091504986446502861139921446816933007401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (672004675948188946107376989163403974698064642758827785019511319897684423100785579818441759327039022014392392798249 : Int) * 826592005070045977734882801952130841944206895825351921037097981605424813845784250658091504986446502861139921446816933007401 = (672004675948188946107376989163403974698064642758827785019511319897684423100785579818441759327039022014392392798249 : Int) * 826592005070045977734882801952130841944206895825351921037097981605424813845784250658091504986446502861139921446816933007401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G026082F01LogP4 * (q11EdgeS005G026082F01LogY ^ 2)) = q11EdgeS005G026082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082F01LogY ^ 2) 4 q11EdgeS005G026082F01LogP4 q11EdgeS005G026082F01LogP5 q11EdgeS005G026082F01LogP4_exact hBridge19
theorem q11EdgeS005G026082F01LogP6_exact : (q11EdgeS005G026082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G026082F01LogP6 := by
  have hBridge1 : q11EdgeS005G026082F01LogP6 = N3.frac (39160367066203161165812623406887630333500788178162193718648122589413454788645927743846257714650545238593948413240416679971605262287759601) (3167739357260169535124722348038763150313387479648626475418763977924892206344879062049290733144862537783639346326706010525898626290297892860752292081) := by simp only [q11EdgeS005G026082F01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082F01LogP5 = N3.frac (672004675948188946107376989163403974698064642758827785019511319897684423100785579818441759327039022014392392798249) (826592005070045977734882801952130841944206895825351921037097981605424813845784250658091504986446502861139921446816933007401) := by simp only [q11EdgeS005G026082F01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082F01LogY = N3.frac (-241399979843) (1957623275709) := by simp only [q11EdgeS005G026082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1957623275709 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1957623275709 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3832288889597635429452681 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-241399979843 : Int) * (-241399979843 : Int) * (3832288889597635429452681 : Int) = (58273950268200806304649 : Int) * 1957623275709 * 1957623275709 := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082F01LogY * q11EdgeS005G026082F01LogY) = N3.frac (58273950268200806304649) (3832288889597635429452681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082F01LogY ^ 2) = (q11EdgeS005G026082F01LogY * q11EdgeS005G026082F01LogY) := pow_two q11EdgeS005G026082F01LogY
  have hBridge10 : (q11EdgeS005G026082F01LogY ^ 2) = N3.frac (58273950268200806304649) (3832288889597635429452681) := hBridge9.trans hBridge8
  have hInt11 : (826592005070045977734882801952130841944206895825351921037097981605424813845784250658091504986446502861139921446816933007401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3832288889597635429452681 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3167739357260169535124722348038763150313387479648626475418763977924892206344879062049290733144862537783639346326706010525898626290297892860752292081 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (672004675948188946107376989163403974698064642758827785019511319897684423100785579818441759327039022014392392798249 : Int) * (58273950268200806304649 : Int) * (3167739357260169535124722348038763150313387479648626475418763977924892206344879062049290733144862537783639346326706010525898626290297892860752292081 : Int) = (39160367066203161165812623406887630333500788178162193718648122589413454788645927743846257714650545238593948413240416679971605262287759601 : Int) * 826592005070045977734882801952130841944206895825351921037097981605424813845784250658091504986446502861139921446816933007401 * 3832288889597635429452681 := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082F01LogP5 * (q11EdgeS005G026082F01LogY ^ 2)) = N3.frac (39160367066203161165812623406887630333500788178162193718648122589413454788645927743846257714650545238593948413240416679971605262287759601) (3167739357260169535124722348038763150313387479648626475418763977924892206344879062049290733144862537783639346326706010525898626290297892860752292081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3167739357260169535124722348038763150313387479648626475418763977924892206344879062049290733144862537783639346326706010525898626290297892860752292081 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3167739357260169535124722348038763150313387479648626475418763977924892206344879062049290733144862537783639346326706010525898626290297892860752292081 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (39160367066203161165812623406887630333500788178162193718648122589413454788645927743846257714650545238593948413240416679971605262287759601 : Int) * 3167739357260169535124722348038763150313387479648626475418763977924892206344879062049290733144862537783639346326706010525898626290297892860752292081 = (39160367066203161165812623406887630333500788178162193718648122589413454788645927743846257714650545238593948413240416679971605262287759601 : Int) * 3167739357260169535124722348038763150313387479648626475418763977924892206344879062049290733144862537783639346326706010525898626290297892860752292081 := by decide +kernel
  have hBridge19 : (q11EdgeS005G026082F01LogP5 * (q11EdgeS005G026082F01LogY ^ 2)) = q11EdgeS005G026082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082F01LogY ^ 2) 5 q11EdgeS005G026082F01LogP5 q11EdgeS005G026082F01LogP6 q11EdgeS005G026082F01LogP5_exact hBridge19
def q11EdgeS005G026082F01LogPositive : QI := ⟨((1251691945279 : Rat) / 1099511627776), ((1251691945289 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G026082F01LogPositive_exact : logPos q11EdgeS005G026082F01LogArgument q11EdgeS005G026082F01LogK = q11EdgeS005G026082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G026082F01LogArgument q11EdgeS005G026082F01LogK q11EdgeS005G026082F01LogDown q11EdgeS005G026082F01LogUp q11EdgeS005G026082F01LogY q11EdgeS005G026082F01LogH0 q11EdgeS005G026082F01LogP6 q11EdgeS005G026082F01LogPositive
    q11EdgeS005G026082F01LogDown_exact q11EdgeS005G026082F01LogUp_exact q11EdgeS005G026082F01LogY_exact q11EdgeS005G026082F01LogH0_exact q11EdgeS005G026082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G026082F01LogDown = N3.frac (858111647933) (1099511627776) := by simp only [q11EdgeS005G026082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G026082F01LogUp = N3.frac (429055823967) (549755813888) := by simp only [q11EdgeS005G026082F01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G026082F01LogY = N3.frac (-241399979843) (1957623275709) := by simp only [q11EdgeS005G026082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G026082F01LogH0 = N3.frac (29078713370098587937943373308793771558843590445928500813040621525165895628076347305066483369816648189232989218289355405584452) (28930720177451609220720898068324579468047241353887317236298429356189868484602448773033202674525627600139897250638592655259035) := by simp only [q11EdgeS005G026082F01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G026082F01LogP6 = N3.frac (39160367066203161165812623406887630333500788178162193718648122589413454788645927743846257714650545238593948413240416679971605262287759601) (3167739357260169535124722348038763150313387479648626475418763977924892206344879062049290733144862537783639346326706010525898626290297892860752292081) := by simp only [q11EdgeS005G026082F01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (858111647933 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G026082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1957623275709 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-241399979843 : Int) * 1 < (0 : Int) * 1957623275709 := by decide +kernel
  have hBridge16 : q11EdgeS005G026082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G026082F01LogY) = N3.frac (241399979843) (1957623275709) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-241399979843) (1957623275709))
  have hInt18 : (1957623275709 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (28930720177451609220720898068324579468047241353887317236298429356189868484602448773033202674525627600139897250638592655259035 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (56635451202403281002501033274945853751678525316757818068992588074156138278185349595668126083524158870254926082457804745881900262618280815 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-241399979843 : Int) * (29078713370098587937943373308793771558843590445928500813040621525165895628076347305066483369816648189232989218289355405584452 : Int) * (56635451202403281002501033274945853751678525316757818068992588074156138278185349595668126083524158870254926082457804745881900262618280815 : Int) = (-7019600821402173727142293251618240668948789422036887477687215147715239121848672064308116457248633587486666046925686721849549802434201036 : Int) * 1957623275709 * 28930720177451609220720898068324579468047241353887317236298429356189868484602448773033202674525627600139897250638592655259035 := by decide +kernel
  have hBridge22 : (q11EdgeS005G026082F01LogY * q11EdgeS005G026082F01LogH0) = N3.frac (-7019600821402173727142293251618240668948789422036887477687215147715239121848672064308116457248633587486666046925686721849549802434201036) (56635451202403281002501033274945853751678525316757818068992588074156138278185349595668126083524158870254926082457804745881900262618280815) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (56635451202403281002501033274945853751678525316757818068992588074156138278185349595668126083524158870254926082457804745881900262618280815 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (56635451202403281002501033274945853751678525316757818068992588074156138278185349595668126083524158870254926082457804745881900262618280815 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-7019600821402173727142293251618240668948789422036887477687215147715239121848672064308116457248633587486666046925686721849549802434201036 : Int) * (56635451202403281002501033274945853751678525316757818068992588074156138278185349595668126083524158870254926082457804745881900262618280815 : Int) = (-14039201642804347454284586503236481337897578844073774955374430295430478243697344128616232914497267174973332093851373443699099604868402072 : Int) * 1 * 56635451202403281002501033274945853751678525316757818068992588074156138278185349595668126083524158870254926082457804745881900262618280815 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G026082F01LogY * q11EdgeS005G026082F01LogH0)) = N3.frac (-14039201642804347454284586503236481337897578844073774955374430295430478243697344128616232914497267174973332093851373443699099604868402072) (56635451202403281002501033274945853751678525316757818068992588074156138278185349595668126083524158870254926082457804745881900262618280815) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1957623275709 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3167739357260169535124722348038763150313387479648626475418763977924892206344879062049290733144862537783639346326706010525898626290297892860752292081 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6201240297151975316703546696836761490025293947825931733131863905989258845355586503226379991439143980440526837863545736833528702579276187787486227025637160360429 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (241399979843 : Int) * (39160367066203161165812623406887630333500788178162193718648122589413454788645927743846257714650545238593948413240416679971605262287759601 : Int) * (6201240297151975316703546696836761490025293947825931733131863905989258845355586503226379991439143980440526837863545736833528702579276187787486227025637160360429 : Int) = (9453311820425924151970047671137623949873125633832966256466318006294200951172118782628521079607624866385538772618018420858066492128617895747029722643 : Int) * 1957623275709 * 3167739357260169535124722348038763150313387479648626475418763977924892206344879062049290733144862537783639346326706010525898626290297892860752292081 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G026082F01LogY) * q11EdgeS005G026082F01LogP6) = N3.frac (9453311820425924151970047671137623949873125633832966256466318006294200951172118782628521079607624866385538772618018420858066492128617895747029722643) (6201240297151975316703546696836761490025293947825931733131863905989258845355586503226379991439143980440526837863545736833528702579276187787486227025637160360429) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1957623275709 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1957623275709 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3832288889597635429452681 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-241399979843 : Int) * (-241399979843 : Int) * (3832288889597635429452681 : Int) = (58273950268200806304649 : Int) * 1957623275709 * 1957623275709 := by decide +kernel
  have hBridge37 : (q11EdgeS005G026082F01LogY * q11EdgeS005G026082F01LogY) = N3.frac (58273950268200806304649) (3832288889597635429452681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G026082F01LogY ^ 2) = (q11EdgeS005G026082F01LogY * q11EdgeS005G026082F01LogY) := pow_two q11EdgeS005G026082F01LogY
  have hBridge39 : (q11EdgeS005G026082F01LogY ^ 2) = N3.frac (58273950268200806304649) (3832288889597635429452681) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3832288889597635429452681 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3832288889597635429452681 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3832288889597635429452681 - (58273950268200806304649 : Int) * 1) * (3832288889597635429452681 : Int) = (3774014939329434623148032 : Int) * 1 * 3832288889597635429452681 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G026082F01LogY ^ 2)) = N3.frac (3774014939329434623148032) (3832288889597635429452681) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6201240297151975316703546696836761490025293947825931733131863905989258845355586503226379991439143980440526837863545736833528702579276187787486227025637160360429 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3832288889597635429452681 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (6106943969529519249421036475028511397781383614422509933283220083133998864194693755416927393003548644701132731507065334910066324529572097656821116510673345445888 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3774014939329434623148032 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (9453311820425924151970047671137623949873125633832966256466318006294200951172118782628521079607624866385538772618018420858066492128617895747029722643 : Int) * 3832288889597635429452681 * (6106943969529519249421036475028511397781383614422509933283220083133998864194693755416927393003548644701132731507065334910066324529572097656821116510673345445888 : Int) = (9453311820425924151970047671137623949873125633832966256466318006294200951172118782628521079607624866385538772618018420858066492128617895747029722643 : Int) * 6201240297151975316703546696836761490025293947825931733131863905989258845355586503226379991439143980440526837863545736833528702579276187787486227025637160360429 * (3774014939329434623148032 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G026082F01LogY) * q11EdgeS005G026082F01LogP6) / ((1 : Rat) - (q11EdgeS005G026082F01LogY ^ 2))) = N3.frac (9453311820425924151970047671137623949873125633832966256466318006294200951172118782628521079607624866385538772618018420858066492128617895747029722643) (6106943969529519249421036475028511397781383614422509933283220083133998864194693755416927393003548644701132731507065334910066324529572097656821116510673345445888) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (6106943969529519249421036475028511397781383614422509933283220083133998864194693755416927393003548644701132731507065334910066324529572097656821116510673345445888 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (3053471984764759624710518237514255698890691807211254966641610041566999432097346877708463696501774322350566365753532667455033162264786048828410558255336672722944 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (9453311820425924151970047671137623949873125633832966256466318006294200951172118782628521079607624866385538772618018420858066492128617895747029722643 : Int) * (3053471984764759624710518237514255698890691807211254966641610041566999432097346877708463696501774322350566365753532667455033162264786048828410558255336672722944 : Int) = (9453311820425924151970047671137623949873125633832966256466318006294200951172118782628521079607624866385538772618018420858066492128617895747029722643 : Int) * 1 * 6106943969529519249421036475028511397781383614422509933283220083133998864194693755416927393003548644701132731507065334910066324529572097656821116510673345445888 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G026082F01LogY) * q11EdgeS005G026082F01LogP6) / ((1 : Rat) - (q11EdgeS005G026082F01LogY ^ 2)))) = N3.frac (9453311820425924151970047671137623949873125633832966256466318006294200951172118782628521079607624866385538772618018420858066492128617895747029722643) (3053471984764759624710518237514255698890691807211254966641610041566999432097346877708463696501774322350566365753532667455033162264786048828410558255336672722944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS005G026082F01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS005G026082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G026082F01LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G026082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((429055823967 : Int) * 1099511627776 - (858111647933 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G026082F01LogUp - q11EdgeS005G026082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (858111647933 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (858111647933 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (858111647933 : Int) = (1 : Int) * 1099511627776 * (858111647933 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G026082F01LogUp - q11EdgeS005G026082F01LogDown) / q11EdgeS005G026082F01LogDown) = N3.frac (1) (858111647933) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (56635451202403281002501033274945853751678525316757818068992588074156138278185349595668126083524158870254926082457804745881900262618280815 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (3053471984764759624710518237514255698890691807211254966641610041566999432097346877708463696501774322350566365753532667455033162264786048828410558255336672722944 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (106871519466766586864868138312998949461174213252393923832456351454844980123407140719796229377562101282269822801373643360926160679267511708994369538936783545303040 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-14039201642804347454284586503236481337897578844073774955374430295430478243697344128616232914497267174973332093851373443699099604868402072 : Int) * 3053471984764759624710518237514255698890691807211254966641610041566999432097346877708463696501774322350566365753532667455033162264786048828410558255336672722944 - (9453311820425924151970047671137623949873125633832966256466318006294200951172118782628521079607624866385538772618018420858066492128617895747029722643 : Int) * 56635451202403281002501033274945853751678525316757818068992588074156138278185349595668126083524158870254926082457804745881900262618280815) * (106871519466766586864868138312998949461174213252393923832456351454844980123407140719796229377562101282269822801373643360926160679267511708994369538936783545303040 : Int) = (-26492078368431840038271472837620510703878528752299912199298670069788998455238879645509474988241574958255566313283347642054459372028321160311246487305955116053657 : Int) * 56635451202403281002501033274945853751678525316757818068992588074156138278185349595668126083524158870254926082457804745881900262618280815 * 3053471984764759624710518237514255698890691807211254966641610041566999432097346877708463696501774322350566365753532667455033162264786048828410558255336672722944 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G026082F01LogY * q11EdgeS005G026082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G026082F01LogY) * q11EdgeS005G026082F01LogP6) / ((1 : Rat) - (q11EdgeS005G026082F01LogY ^ 2))))) = N3.frac (-26492078368431840038271472837620510703878528752299912199298670069788998455238879645509474988241574958255566313283347642054459372028321160311246487305955116053657) (106871519466766586864868138312998949461174213252393923832456351454844980123407140719796229377562101282269822801373643360926160679267511708994369538936783545303040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G026082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (106871519466766586864868138312998949461174213252393923832456351454844980123407140719796229377562101282269822801373643360926160679267511708994369538936783545303040 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (10192062327076586424338163214969534822575970959891693480725894113049028408375467369060156762844286087252599983346332870571724002768279238604962304967573504000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-26492078368431840038271472837620510703878528752299912199298670069788998455238879645509474988241574958255566313283347642054459372028321160311246487305955116053657 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 106871519466766586864868138312998949461174213252393923832456351454844980123407140719796229377562101282269822801373643360926160679267511708994369538936783545303040) * (10192062327076586424338163214969534822575970959891693480725894113049028408375467369060156762844286087252599983346332870571724002768279238604962304967573504000000000000000000000 : Int) = (11602717059389238246947519312908272072718259845294696945515791901675357487603443576432345452915782557594460418102919690231587837488061232718107295789237378704294741230900758711 : Int) * 106871519466766586864868138312998949461174213252393923832456351454844980123407140719796229377562101282269822801373643360926160679267511708994369538936783545303040 * 500000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G026082F01LogY * q11EdgeS005G026082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G026082F01LogY) * q11EdgeS005G026082F01LogP6) / ((1 : Rat) - (q11EdgeS005G026082F01LogY ^ 2))))) + ((q11EdgeS005G026082F01LogK : Rat) * L2.lo)) = N3.frac (11602717059389238246947519312908272072718259845294696945515791901675357487603443576432345452915782557594460418102919690231587837488061232718107295789237378704294741230900758711) (10192062327076586424338163214969534822575970959891693480725894113049028408375467369060156762844286087252599983346332870571724002768279238604962304967573504000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (56635451202403281002501033274945853751678525316757818068992588074156138278185349595668126083524158870254926082457804745881900262618280815 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (3053471984764759624710518237514255698890691807211254966641610041566999432097346877708463696501774322350566365753532667455033162264786048828410558255336672722944 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (35623839822255528954956046104332983153724737750797974610818783818281660041135713573265409792520700427423274267124547786975386893089170569664789846312261181767680 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-14039201642804347454284586503236481337897578844073774955374430295430478243697344128616232914497267174973332093851373443699099604868402072 : Int) * 3053471984764759624710518237514255698890691807211254966641610041566999432097346877708463696501774322350566365753532667455033162264786048828410558255336672722944 + (9453311820425924151970047671137623949873125633832966256466318006294200951172118782628521079607624866385538772618018420858066492128617895747029722643 : Int) * 56635451202403281002501033274945853751678525316757818068992588074156138278185349595668126083524158870254926082457804745881900262618280815) * (35623839822255528954956046104332983153724737750797974610818783818281660041135713573265409792520700427423274267124547786975386893089170569664789846312261181767680 : Int) = (-8830692789256702736947219382327535788966298358602931134976787477278785398266095192975808891152526160894344190878786642657066027522752168620747744867887678489549 : Int) * 56635451202403281002501033274945853751678525316757818068992588074156138278185349595668126083524158870254926082457804745881900262618280815 * 3053471984764759624710518237514255698890691807211254966641610041566999432097346877708463696501774322350566365753532667455033162264786048828410558255336672722944 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G026082F01LogY * q11EdgeS005G026082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G026082F01LogY) * q11EdgeS005G026082F01LogP6) / ((1 : Rat) - (q11EdgeS005G026082F01LogY ^ 2))))) = N3.frac (-8830692789256702736947219382327535788966298358602931134976787477278785398266095192975808891152526160894344190878786642657066027522752168620747744867887678489549) (35623839822255528954956046104332983153724737750797974610818783818281660041135713573265409792520700427423274267124547786975386893089170569664789846312261181767680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (35623839822255528954956046104332983153724737750797974610818783818281660041135713573265409792520700427423274267124547786975386893089170569664789846312261181767680 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (858111647933 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (35623839822255528954956046104332983153724737750797974610818783818281660041135713573265409792520700427423274267124547786975386893089170569664789846312261181767680 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-8830692789256702736947219382327535788966298358602931134976787477278785398266095192975808891152526160894344190878786642657066027522752168620747744867887678489549 : Int) * 858111647933 + (1 : Int) * 35623839822255528954956046104332983153724737750797974610818783818281660041135713573265409792520700427423274267124547786975386893089170569664789846312261181767680) * (35623839822255528954956046104332983153724737750797974610818783818281660041135713573265409792520700427423274267124547786975386893089170569664789846312261181767680 : Int) = (-8830692789215188512186297617035360423484126588058417740401259734241577327875498885911922414055613704395427356442749827347062201059432044493809406319464130544589 : Int) * 35623839822255528954956046104332983153724737750797974610818783818281660041135713573265409792520700427423274267124547786975386893089170569664789846312261181767680 * 858111647933 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G026082F01LogY * q11EdgeS005G026082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G026082F01LogY) * q11EdgeS005G026082F01LogP6) / ((1 : Rat) - (q11EdgeS005G026082F01LogY ^ 2))))) + ((q11EdgeS005G026082F01LogUp - q11EdgeS005G026082F01LogDown) / q11EdgeS005G026082F01LogDown)) = N3.frac (-8830692789215188512186297617035360423484126588058417740401259734241577327875498885911922414055613704395427356442749827347062201059432044493809406319464130544589) (35623839822255528954956046104332983153724737750797974610818783818281660041135713573265409792520700427423274267124547786975386893089170569664789846312261181767680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G026082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (35623839822255528954956046104332983153724737750797974610818783818281660041135713573265409792520700427423274267124547786975386893089170569664789846312261181767680 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (3397354109025528808112721071656511607525323653297231160241964704349676136125155789686718920948095362417533327782110956857241334256093079534987434989191168000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-8830692789215188512186297617035360423484126588058417740401259734241577327875498885911922414055613704395427356442749827347062201059432044493809406319464130544589 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 35623839822255528954956046104332983153724737750797974610818783818281660041135713573265409792520700427423274267124547786975386893089170569664789846312261181767680) * (3397354109025528808112721071656511607525323653297231160241964704349676136125155789686718920948095362417533327782110956857241334256093079534987434989191168000000000000000000000 : Int) = (3867572353154741075586914797972647526308126628244653648390099505884820647191682822122403092787670905991572252160297824021040182026913492366087956352267312493649303591639312323 : Int) * 35623839822255528954956046104332983153724737750797974610818783818281660041135713573265409792520700427423274267124547786975386893089170569664789846312261181767680 * 250000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G026082F01LogY * q11EdgeS005G026082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G026082F01LogY) * q11EdgeS005G026082F01LogP6) / ((1 : Rat) - (q11EdgeS005G026082F01LogY ^ 2))))) + ((q11EdgeS005G026082F01LogUp - q11EdgeS005G026082F01LogDown) / q11EdgeS005G026082F01LogDown)) + ((q11EdgeS005G026082F01LogK : Rat) * L2.hi)) = N3.frac (3867572353154741075586914797972647526308126628244653648390099505884820647191682822122403092787670905991572252160297824021040182026913492366087956352267312493649303591639312323) (3397354109025528808112721071656511607525323653297231160241964704349676136125155789686718920948095362417533327782110956857241334256093079534987434989191168000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (10192062327076586424338163214969534822575970959891693480725894113049028408375467369060156762844286087252599983346332870571724002768279238604962304967573504000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (1251691945279 : Int) * 10192062327076586424338163214969534822575970959891693480725894113049028408375467369060156762844286087252599983346332870571724002768279238604962304967573504000000000000000000000 ≤ (11602717059389238246947519312908272072718259845294696945515791901675357487603443576432345452915782557594460418102919690231587837488061232718107295789237378704294741230900758711 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (11602717059389238246947519312908272072718259845294696945515791901675357487603443576432345452915782557594460418102919690231587837488061232718107295789237378704294741230900758711 : Int) * 1099511627776 < ((1251691945279 : Int)+1) * 10192062327076586424338163214969534822575970959891693480725894113049028408375467369060156762844286087252599983346332870571724002768279238604962304967573504000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G026082F01LogY * q11EdgeS005G026082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G026082F01LogY) * q11EdgeS005G026082F01LogP6) / ((1 : Rat) - (q11EdgeS005G026082F01LogY ^ 2))))) + ((q11EdgeS005G026082F01LogK : Rat) * L2.lo))) = N3.frac (1251691945279) 1099511627776 := root129_rdn_cert (1251691945279 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (3397354109025528808112721071656511607525323653297231160241964704349676136125155789686718920948095362417533327782110956857241334256093079534987434989191168000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((1251691945289 : Int)-1) * 3397354109025528808112721071656511607525323653297231160241964704349676136125155789686718920948095362417533327782110956857241334256093079534987434989191168000000000000000000000 < (3867572353154741075586914797972647526308126628244653648390099505884820647191682822122403092787670905991572252160297824021040182026913492366087956352267312493649303591639312323 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (3867572353154741075586914797972647526308126628244653648390099505884820647191682822122403092787670905991572252160297824021040182026913492366087956352267312493649303591639312323 : Int) * 1099511627776 ≤ (1251691945289 : Int) * 3397354109025528808112721071656511607525323653297231160241964704349676136125155789686718920948095362417533327782110956857241334256093079534987434989191168000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G026082F01LogY * q11EdgeS005G026082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G026082F01LogY) * q11EdgeS005G026082F01LogP6) / ((1 : Rat) - (q11EdgeS005G026082F01LogY ^ 2))))) + ((q11EdgeS005G026082F01LogUp - q11EdgeS005G026082F01LogDown) / q11EdgeS005G026082F01LogDown)) + ((q11EdgeS005G026082F01LogK : Rat) * L2.hi))) = N3.frac (1251691945289) 1099511627776 := root129_rup_cert (1251691945289 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G026082F01LogPositive.lo = N3.frac (1251691945279) (1099511627776) := by simp only [q11EdgeS005G026082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G026082F01LogPositive.hi = N3.frac (1251691945289) (1099511627776) := by simp only [q11EdgeS005G026082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (1251691945279 : Int) * 1099511627776 = (1251691945279 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G026082F01LogY * q11EdgeS005G026082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G026082F01LogY) * q11EdgeS005G026082F01LogP6) / ((1 : Rat) - (q11EdgeS005G026082F01LogY ^ 2))))) + ((q11EdgeS005G026082F01LogK : Rat) * L2.lo))) = q11EdgeS005G026082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (1251691945289 : Int) * 1099511627776 = (1251691945289 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G026082F01LogY * q11EdgeS005G026082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G026082F01LogY) * q11EdgeS005G026082F01LogP6) / ((1 : Rat) - (q11EdgeS005G026082F01LogY ^ 2))))) + ((q11EdgeS005G026082F01LogUp - q11EdgeS005G026082F01LogDown) / q11EdgeS005G026082F01LogDown)) + ((q11EdgeS005G026082F01LogK : Rat) * L2.hi))) = q11EdgeS005G026082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G026082F01LogValue : QI := ⟨((1251691945279 : Rat) / 1099511627776), ((1251691945289 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G026082F01LogValue_exact : logI q11EdgeS005G026082F01LogArgument = q11EdgeS005G026082F01LogValue := by
  refine q11LogI082_exact q11EdgeS005G026082F01LogArgument q11EdgeS005G026082F01LogK q11EdgeS005G026082F01LogPositive q11EdgeS005G026082F01LogValue q11EdgeS005G026082F01LogK_exact q11EdgeS005G026082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G026082F01LogArgument = N3.frac (435544740038208998432017345317185348872214921) (139517540416232055270338490418914648025000000) := by simp only [q11EdgeS005G026082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (139517540416232055270338490418914648025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 139517540416232055270338490418914648025000000 < (435544740038208998432017345317185348872214921 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G026082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G026082F01LogPositive.lo = N3.frac (1251691945279) (1099511627776) := by simp only [q11EdgeS005G026082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G026082F01LogPositive.hi = N3.frac (1251691945289) (1099511627776) := by simp only [q11EdgeS005G026082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G026082F01LogValue.lo = N3.frac (1251691945279) (1099511627776) := by simp only [q11EdgeS005G026082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G026082F01LogValue.hi = N3.frac (1251691945289) (1099511627776) := by simp only [q11EdgeS005G026082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1251691945279 : Int) * 1099511627776 = (1251691945279 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G026082F01LogPositive.lo = q11EdgeS005G026082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1251691945289 : Int) * 1099511627776 = (1251691945289 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G026082F01LogPositive.hi = q11EdgeS005G026082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G026082F01AtanMagnitude : Rat := ((19139255998288449606589 : Rat) / 8320674243725000000000)
def q11EdgeS005G026082F01AtanReduced : Rat := ((8320674243725000000000 : Rat) / 19139255998288449606589)
def q11EdgeS005G026082F01AtanRatio : Rat := ((-2497907510838449606589 : Rat) / 46599186240301899213178)
def q11EdgeS005G026082F01AtanDown : Rat := ((-58938332939 : Rat) / 1099511627776)
def q11EdgeS005G026082F01AtanUp : Rat := ((-29469166469 : Rat) / 549755813888)
def q11EdgeS005G026082F01AtanIndex : Nat := 2
theorem q11EdgeS005G026082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G026082F01AtanArgument = q11EdgeS005G026082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS005G026082F01AtanArgument = N3.frac (19139255998288449606589) (8320674243725000000000) := by simp only [q11EdgeS005G026082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (8320674243725000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 8320674243725000000000 ≤ (19139255998288449606589 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G026082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G026082F01AtanMagnitude = N3.frac (19139255998288449606589) (8320674243725000000000) := by simp only [q11EdgeS005G026082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (19139255998288449606589 : Int) * 8320674243725000000000 = (19139255998288449606589 : Int) * 8320674243725000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G026082F01AtanArgument = q11EdgeS005G026082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G026082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS005G026082F01AtanMagnitude = q11EdgeS005G026082F01AtanReduced := by
  have hBridge1 : q11EdgeS005G026082F01AtanMagnitude = N3.frac (19139255998288449606589) (8320674243725000000000) := by simp only [q11EdgeS005G026082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (8320674243725000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 8320674243725000000000 < (19139255998288449606589 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G026082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (19139255998288449606589 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (19139255998288449606589 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 8320674243725000000000 * (19139255998288449606589 : Int) = (8320674243725000000000 : Int) * 1 * (19139255998288449606589 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G026082F01AtanMagnitude) = N3.frac (8320674243725000000000) (19139255998288449606589) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G026082F01AtanReduced = N3.frac (8320674243725000000000) (19139255998288449606589) := by simp only [q11EdgeS005G026082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (19139255998288449606589 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (19139255998288449606589 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (8320674243725000000000 : Int) * 19139255998288449606589 = (8320674243725000000000 : Int) * 19139255998288449606589 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G026082F01AtanMagnitude) = q11EdgeS005G026082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G026082F01AtanIndex_exact : atIdx q11EdgeS005G026082F01AtanReduced = q11EdgeS005G026082F01AtanIndex := by
  have hBridge1 : q11EdgeS005G026082F01AtanReduced = N3.frac (8320674243725000000000) (19139255998288449606589) := by simp only [q11EdgeS005G026082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (19139255998288449606589 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 19139255998288449606589 ≤ (8320674243725000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G026082F01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (19139255998288449606589 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 19139255998288449606589 ≤ (8320674243725000000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G026082F01AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (19139255998288449606589 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (8320674243725000000000 : Int) * 8 < (5 : Int) * 19139255998288449606589 := by decide +kernel
  have hBridge37 : q11EdgeS005G026082F01AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G026082F01AtanIndex]
theorem q11EdgeS005G026082F01AtanRatio_exact : (q11EdgeS005G026082F01AtanReduced - (q11EdgeS005G026082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS005G026082F01AtanReduced * ((q11EdgeS005G026082F01AtanIndex : Rat) / 4)) = q11EdgeS005G026082F01AtanRatio := by
  have hBridge1 : q11EdgeS005G026082F01AtanReduced = N3.frac (8320674243725000000000) (19139255998288449606589) := by simp only [q11EdgeS005G026082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G026082F01AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G026082F01AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G026082F01AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G026082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (19139255998288449606589 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (38278511996576899213178 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((8320674243725000000000 : Int) * 2 - (1 : Int) * 19139255998288449606589) * (38278511996576899213178 : Int) = (-2497907510838449606589 : Int) * 19139255998288449606589 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G026082F01AtanReduced - ((q11EdgeS005G026082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-2497907510838449606589) (38278511996576899213178) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (19139255998288449606589 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (19139255998288449606589 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (8320674243725000000000 : Int) * (1 : Int) * (19139255998288449606589 : Int) = (4160337121862500000000 : Int) * 19139255998288449606589 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G026082F01AtanReduced * ((q11EdgeS005G026082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (4160337121862500000000) (19139255998288449606589) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (19139255998288449606589 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (19139255998288449606589 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 19139255998288449606589 + (4160337121862500000000 : Int) * 1) * (19139255998288449606589 : Int) = (23299593120150949606589 : Int) * 1 * 19139255998288449606589 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G026082F01AtanReduced * ((q11EdgeS005G026082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (23299593120150949606589) (19139255998288449606589) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (38278511996576899213178 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (19139255998288449606589 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (46599186240301899213178 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (23299593120150949606589 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-2497907510838449606589 : Int) * 19139255998288449606589 * (46599186240301899213178 : Int) = (-2497907510838449606589 : Int) * 38278511996576899213178 * (23299593120150949606589 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G026082F01AtanReduced - ((q11EdgeS005G026082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G026082F01AtanReduced * ((q11EdgeS005G026082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-2497907510838449606589) (46599186240301899213178) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G026082F01AtanRatio = N3.frac (-2497907510838449606589) (46599186240301899213178) := by simp only [q11EdgeS005G026082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (46599186240301899213178 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (46599186240301899213178 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-2497907510838449606589 : Int) * 46599186240301899213178 = (-2497907510838449606589 : Int) * 46599186240301899213178 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G026082F01AtanReduced - ((q11EdgeS005G026082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G026082F01AtanReduced * ((q11EdgeS005G026082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G026082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G026082F01AtanDown_exact : rdn q11EdgeS005G026082F01AtanRatio = q11EdgeS005G026082F01AtanDown := by
  have hBridge1 : q11EdgeS005G026082F01AtanRatio = N3.frac (-2497907510838449606589) (46599186240301899213178) := by simp only [q11EdgeS005G026082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (46599186240301899213178 : Nat) := by decide +kernel
  have hInt3 : (-58938332939 : Int) * 46599186240301899213178 ≤ (-2497907510838449606589 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-2497907510838449606589 : Int) * 1099511627776 < ((-58938332939 : Int)+1) * 46599186240301899213178 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G026082F01AtanRatio) = N3.frac (-58938332939) 1099511627776 := root129_rdn_cert (-58938332939 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G026082F01AtanDown = N3.frac (-58938332939) (1099511627776) := by simp only [q11EdgeS005G026082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-58938332939 : Int) * 1099511627776 = (-58938332939 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G026082F01AtanRatio) = q11EdgeS005G026082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G026082F01AtanUp_exact : rup q11EdgeS005G026082F01AtanRatio = q11EdgeS005G026082F01AtanUp := by
  have hBridge1 : q11EdgeS005G026082F01AtanRatio = N3.frac (-2497907510838449606589) (46599186240301899213178) := by simp only [q11EdgeS005G026082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (46599186240301899213178 : Nat) := by decide +kernel
  have hInt3 : ((-58938332938 : Int)-1) * 46599186240301899213178 < (-2497907510838449606589 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-2497907510838449606589 : Int) * 1099511627776 ≤ (-58938332938 : Int) * 46599186240301899213178 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G026082F01AtanRatio) = N3.frac (-58938332938) 1099511627776 := root129_rup_cert (-58938332938 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G026082F01AtanUp = N3.frac (-29469166469) (549755813888) := by simp only [q11EdgeS005G026082F01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-58938332938 : Int) * 549755813888 = (-29469166469 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G026082F01AtanRatio) = q11EdgeS005G026082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G026082F01AtanH0 : Rat := ((8938940661567167513507447661637313194645640399556364166282877674028221991391213020870064829034355801708324895951942256299773 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G026082F01AtanH1 : Rat := ((2462820418309229707982606134344375345312736894370586592509223698775656553879102363208210113734977627 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G026082F01AtanH2 : Rat := ((1221917574381321541793663093332474960509301086268499116066133365164347767693 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G026082F01AtanH3 : Rat := ((144366062468483775852080654993733788002645112569615 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G026082F01AtanH4 : Rat := ((13266920471954265210368447 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G026082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G026082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G026082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G026082F01AtanP1 : Rat := ((3473727089628412377721 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G026082F01AtanP2 : Rat := ((12066779893218280120499577684810960777153841 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G026082F01AtanP3 : Rat := ((41916700199655780888702821110173104303004197970472564237817976361 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G026082F01AtanP4 : Rat := ((145607176991376967787219488455142096177772539947703973014270209379050449762812581053281 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G026082F01AtanP5 : Rat := ((505799595159265044719538408476351683572376985404668042150633520562245378178181295735453876573194347798352601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G026082F01AtanP6 : Rat := ((1757009755627822981417409925535296585972330528593471841865175036629091741945603598632960064018892945185312859259509088441154802321 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G026082F01AtanH6_exact : hsum (-q11EdgeS005G026082F01AtanDown ^ 2) 6 0 = q11EdgeS005G026082F01AtanH6 := by
  have hBridge1 : q11EdgeS005G026082F01AtanDown = N3.frac (-58938332939) (1099511627776) := by simp only [q11EdgeS005G026082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-58938332939 : Int) * (-58938332939 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3473727089628412377721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G026082F01AtanDown * q11EdgeS005G026082F01AtanDown) = N3.frac (3473727089628412377721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082F01AtanDown ^ 2) = (q11EdgeS005G026082F01AtanDown * q11EdgeS005G026082F01AtanDown) := pow_two q11EdgeS005G026082F01AtanDown
  have hBridge8 : (q11EdgeS005G026082F01AtanDown ^ 2) = N3.frac (3473727089628412377721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082F01AtanDown ^ 2)) = N3.frac (-3473727089628412377721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3473727089628412377721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082F01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G026082F01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G026082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G026082F01AtanH5_exact : hsum (-q11EdgeS005G026082F01AtanDown ^ 2) 5 1 = q11EdgeS005G026082F01AtanH5 := by
  have hBridge1 : q11EdgeS005G026082F01AtanDown = N3.frac (-58938332939) (1099511627776) := by simp only [q11EdgeS005G026082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-58938332939 : Int) * (-58938332939 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3473727089628412377721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G026082F01AtanDown * q11EdgeS005G026082F01AtanDown) = N3.frac (3473727089628412377721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082F01AtanDown ^ 2) = (q11EdgeS005G026082F01AtanDown * q11EdgeS005G026082F01AtanDown) := pow_two q11EdgeS005G026082F01AtanDown
  have hBridge8 : (q11EdgeS005G026082F01AtanDown ^ 2) = N3.frac (3473727089628412377721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082F01AtanDown ^ 2)) = N3.frac (-3473727089628412377721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3473727089628412377721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082F01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G026082F01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G026082F01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G026082F01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-3473727089628412377721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G026082F01AtanDown ^ 2)) * q11EdgeS005G026082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G026082F01AtanDown ^ 2)) * q11EdgeS005G026082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G026082F01AtanDown ^ 2)) * q11EdgeS005G026082F01AtanH6)) = q11EdgeS005G026082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G026082F01AtanDown ^ 2) 5 0 q11EdgeS005G026082F01AtanH6 q11EdgeS005G026082F01AtanH5 q11EdgeS005G026082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_401a4d28331958e6 : q11EdgeS005G026082F01AtanH4 = N3.frac (13266920471954265210368447) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G026082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082F01AtanH4_exact : hsum (-q11EdgeS005G026082F01AtanDown ^ 2) 4 2 = q11EdgeS005G026082F01AtanH4 := by
  have hBridge1 : q11EdgeS005G026082F01AtanDown = N3.frac (-58938332939) (1099511627776) := by simp only [q11EdgeS005G026082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-58938332939 : Int) * (-58938332939 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3473727089628412377721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G026082F01AtanDown * q11EdgeS005G026082F01AtanDown) = N3.frac (3473727089628412377721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082F01AtanDown ^ 2) = (q11EdgeS005G026082F01AtanDown * q11EdgeS005G026082F01AtanDown) := pow_two q11EdgeS005G026082F01AtanDown
  have hBridge8 : (q11EdgeS005G026082F01AtanDown ^ 2) = N3.frac (3473727089628412377721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082F01AtanDown ^ 2)) = N3.frac (-3473727089628412377721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3473727089628412377721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082F01AtanH4 = N3.frac (13266920471954265210368447) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_401a4d28331958e6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G026082F01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G026082F01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3473727089628412377721 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3473727089628412377721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G026082F01AtanDown ^ 2)) * q11EdgeS005G026082F01AtanH5) = N3.frac (-3473727089628412377721) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3473727089628412377721 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13266920471954265210368447 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G026082F01AtanDown ^ 2)) * q11EdgeS005G026082F01AtanH5)) = N3.frac (13266920471954265210368447) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13266920471954265210368447 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13266920471954265210368447 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G026082F01AtanDown ^ 2)) * q11EdgeS005G026082F01AtanH5)) = q11EdgeS005G026082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G026082F01AtanDown ^ 2) 4 1 q11EdgeS005G026082F01AtanH5 q11EdgeS005G026082F01AtanH4 q11EdgeS005G026082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a611ee250387e310 : q11EdgeS005G026082F01AtanH3 = N3.frac (144366062468483775852080654993733788002645112569615) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G026082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082F01AtanH3_exact : hsum (-q11EdgeS005G026082F01AtanDown ^ 2) 3 3 = q11EdgeS005G026082F01AtanH3 := by
  have hBridge1 : q11EdgeS005G026082F01AtanDown = N3.frac (-58938332939) (1099511627776) := by simp only [q11EdgeS005G026082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-58938332939 : Int) * (-58938332939 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3473727089628412377721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G026082F01AtanDown * q11EdgeS005G026082F01AtanDown) = N3.frac (3473727089628412377721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082F01AtanDown ^ 2) = (q11EdgeS005G026082F01AtanDown * q11EdgeS005G026082F01AtanDown) := pow_two q11EdgeS005G026082F01AtanDown
  have hBridge8 : (q11EdgeS005G026082F01AtanDown ^ 2) = N3.frac (3473727089628412377721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082F01AtanDown ^ 2)) = N3.frac (-3473727089628412377721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3473727089628412377721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082F01AtanH3 = N3.frac (144366062468483775852080654993733788002645112569615) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a611ee250387e310
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G026082F01AtanH4 = N3.frac (13266920471954265210368447) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_401a4d28331958e6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3473727089628412377721 : Int) * (13266920471954265210368447 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-46085661039373292869163349311175849041744169287 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G026082F01AtanDown ^ 2)) * q11EdgeS005G026082F01AtanH4) = N3.frac (-46085661039373292869163349311175849041744169287) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-46085661039373292869163349311175849041744169287 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144366062468483775852080654993733788002645112569615 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G026082F01AtanDown ^ 2)) * q11EdgeS005G026082F01AtanH4)) = N3.frac (144366062468483775852080654993733788002645112569615) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144366062468483775852080654993733788002645112569615 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144366062468483775852080654993733788002645112569615 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G026082F01AtanDown ^ 2)) * q11EdgeS005G026082F01AtanH4)) = q11EdgeS005G026082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G026082F01AtanDown ^ 2) 3 2 q11EdgeS005G026082F01AtanH4 q11EdgeS005G026082F01AtanH3 q11EdgeS005G026082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3093ee7ba6d87bba : q11EdgeS005G026082F01AtanH2 = N3.frac (1221917574381321541793663093332474960509301086268499116066133365164347767693) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G026082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082F01AtanH2_exact : hsum (-q11EdgeS005G026082F01AtanDown ^ 2) 2 4 = q11EdgeS005G026082F01AtanH2 := by
  have hBridge1 : q11EdgeS005G026082F01AtanDown = N3.frac (-58938332939) (1099511627776) := by simp only [q11EdgeS005G026082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-58938332939 : Int) * (-58938332939 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3473727089628412377721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G026082F01AtanDown * q11EdgeS005G026082F01AtanDown) = N3.frac (3473727089628412377721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082F01AtanDown ^ 2) = (q11EdgeS005G026082F01AtanDown * q11EdgeS005G026082F01AtanDown) := pow_two q11EdgeS005G026082F01AtanDown
  have hBridge8 : (q11EdgeS005G026082F01AtanDown ^ 2) = N3.frac (3473727089628412377721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082F01AtanDown ^ 2)) = N3.frac (-3473727089628412377721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3473727089628412377721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082F01AtanH2 = N3.frac (1221917574381321541793663093332474960509301086268499116066133365164347767693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3093ee7ba6d87bba
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G026082F01AtanH3 = N3.frac (144366062468483775852080654993733788002645112569615) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a611ee250387e310
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3473727089628412377721 : Int) * (144366062468483775852080654993733788002645112569615 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-501488302019759721512414936473514191829050853260964382427946466287547415 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G026082F01AtanDown ^ 2)) * q11EdgeS005G026082F01AtanH3) = N3.frac (-501488302019759721512414936473514191829050853260964382427946466287547415) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-501488302019759721512414936473514191829050853260964382427946466287547415 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1221917574381321541793663093332474960509301086268499116066133365164347767693 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G026082F01AtanDown ^ 2)) * q11EdgeS005G026082F01AtanH3)) = N3.frac (1221917574381321541793663093332474960509301086268499116066133365164347767693) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1221917574381321541793663093332474960509301086268499116066133365164347767693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1221917574381321541793663093332474960509301086268499116066133365164347767693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G026082F01AtanDown ^ 2)) * q11EdgeS005G026082F01AtanH3)) = q11EdgeS005G026082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G026082F01AtanDown ^ 2) 2 3 q11EdgeS005G026082F01AtanH3 q11EdgeS005G026082F01AtanH2 q11EdgeS005G026082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_47156d94916a277a : q11EdgeS005G026082F01AtanH1 = N3.frac (2462820418309229707982606134344375345312736894370586592509223698775656553879102363208210113734977627) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G026082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082F01AtanH1_exact : hsum (-q11EdgeS005G026082F01AtanDown ^ 2) 1 5 = q11EdgeS005G026082F01AtanH1 := by
  have hBridge1 : q11EdgeS005G026082F01AtanDown = N3.frac (-58938332939) (1099511627776) := by simp only [q11EdgeS005G026082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-58938332939 : Int) * (-58938332939 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3473727089628412377721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G026082F01AtanDown * q11EdgeS005G026082F01AtanDown) = N3.frac (3473727089628412377721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082F01AtanDown ^ 2) = (q11EdgeS005G026082F01AtanDown * q11EdgeS005G026082F01AtanDown) := pow_two q11EdgeS005G026082F01AtanDown
  have hBridge8 : (q11EdgeS005G026082F01AtanDown ^ 2) = N3.frac (3473727089628412377721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082F01AtanDown ^ 2)) = N3.frac (-3473727089628412377721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3473727089628412377721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082F01AtanH1 = N3.frac (2462820418309229707982606134344375345312736894370586592509223698775656553879102363208210113734977627) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_47156d94916a277a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G026082F01AtanH2 = N3.frac (1221917574381321541793663093332474960509301086268499116066133365164347767693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3093ee7ba6d87bba
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3473727089628412377721 : Int) * (1221917574381321541793663093332474960509301086268499116066133365164347767693 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-4244608179421437183643936281457347053386828951347356779609358259007229397537472068311096676767653 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G026082F01AtanDown ^ 2)) * q11EdgeS005G026082F01AtanH2) = N3.frac (-4244608179421437183643936281457347053386828951347356779609358259007229397537472068311096676767653) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-4244608179421437183643936281457347053386828951347356779609358259007229397537472068311096676767653 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2462820418309229707982606134344375345312736894370586592509223698775656553879102363208210113734977627 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G026082F01AtanDown ^ 2)) * q11EdgeS005G026082F01AtanH2)) = N3.frac (2462820418309229707982606134344375345312736894370586592509223698775656553879102363208210113734977627) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2462820418309229707982606134344375345312736894370586592509223698775656553879102363208210113734977627 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2462820418309229707982606134344375345312736894370586592509223698775656553879102363208210113734977627 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G026082F01AtanDown ^ 2)) * q11EdgeS005G026082F01AtanH2)) = q11EdgeS005G026082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G026082F01AtanDown ^ 2) 1 4 q11EdgeS005G026082F01AtanH2 q11EdgeS005G026082F01AtanH1 q11EdgeS005G026082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e27ee8094f1efe36 : q11EdgeS005G026082F01AtanH0 = N3.frac (8938940661567167513507447661637313194645640399556364166282877674028221991391213020870064829034355801708324895951942256299773) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G026082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082F01AtanH0_exact : hsum (-q11EdgeS005G026082F01AtanDown ^ 2) 0 6 = q11EdgeS005G026082F01AtanH0 := by
  have hBridge1 : q11EdgeS005G026082F01AtanDown = N3.frac (-58938332939) (1099511627776) := by simp only [q11EdgeS005G026082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-58938332939 : Int) * (-58938332939 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3473727089628412377721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G026082F01AtanDown * q11EdgeS005G026082F01AtanDown) = N3.frac (3473727089628412377721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082F01AtanDown ^ 2) = (q11EdgeS005G026082F01AtanDown * q11EdgeS005G026082F01AtanDown) := pow_two q11EdgeS005G026082F01AtanDown
  have hBridge8 : (q11EdgeS005G026082F01AtanDown ^ 2) = N3.frac (3473727089628412377721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082F01AtanDown ^ 2)) = N3.frac (-3473727089628412377721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3473727089628412377721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082F01AtanH0 = N3.frac (8938940661567167513507447661637313194645640399556364166282877674028221991391213020870064829034355801708324895951942256299773) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e27ee8094f1efe36
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G026082F01AtanH1 = N3.frac (2462820418309229707982606134344375345312736894370586592509223698775656553879102363208210113734977627) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_47156d94916a277a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3473727089628412377721 : Int) * (2462820418309229707982606134344375345312736894370586592509223698775656553879102363208210113734977627 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-8555166003970749650312269353122949906790172596895305675356996385122018897141718521656320081321784217079594933627808248067 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G026082F01AtanDown ^ 2)) * q11EdgeS005G026082F01AtanH1) = N3.frac (-8555166003970749650312269353122949906790172596895305675356996385122018897141718521656320081321784217079594933627808248067) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-8555166003970749650312269353122949906790172596895305675356996385122018897141718521656320081321784217079594933627808248067 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8938940661567167513507447661637313194645640399556364166282877674028221991391213020870064829034355801708324895951942256299773 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G026082F01AtanDown ^ 2)) * q11EdgeS005G026082F01AtanH1)) = N3.frac (8938940661567167513507447661637313194645640399556364166282877674028221991391213020870064829034355801708324895951942256299773) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8938940661567167513507447661637313194645640399556364166282877674028221991391213020870064829034355801708324895951942256299773 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8938940661567167513507447661637313194645640399556364166282877674028221991391213020870064829034355801708324895951942256299773 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G026082F01AtanDown ^ 2)) * q11EdgeS005G026082F01AtanH1)) = q11EdgeS005G026082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G026082F01AtanDown ^ 2) 0 5 q11EdgeS005G026082F01AtanH1 q11EdgeS005G026082F01AtanH0 q11EdgeS005G026082F01AtanH1_exact hBridge33
theorem q11EdgeS005G026082F01AtanP0_exact : (q11EdgeS005G026082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G026082F01AtanP0 := by
  have hBridge1 : q11EdgeS005G026082F01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G026082F01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G026082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2be5711ccd3464b1 : q11EdgeS005G026082F01AtanP1 = N3.frac (3473727089628412377721) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G026082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082F01AtanP1_exact : (q11EdgeS005G026082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G026082F01AtanP1 := by
  have hBridge1 : q11EdgeS005G026082F01AtanP1 = N3.frac (3473727089628412377721) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2be5711ccd3464b1
  have hBridge2 : q11EdgeS005G026082F01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G026082F01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082F01AtanDown = N3.frac (-58938332939) (1099511627776) := by simp only [q11EdgeS005G026082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-58938332939 : Int) * (-58938332939 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3473727089628412377721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G026082F01AtanDown * q11EdgeS005G026082F01AtanDown) = N3.frac (3473727089628412377721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082F01AtanDown ^ 2) = (q11EdgeS005G026082F01AtanDown * q11EdgeS005G026082F01AtanDown) := pow_two q11EdgeS005G026082F01AtanDown
  have hBridge10 : (q11EdgeS005G026082F01AtanDown ^ 2) = N3.frac (3473727089628412377721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3473727089628412377721 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3473727089628412377721 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G026082F01AtanP0 * (q11EdgeS005G026082F01AtanDown ^ 2)) = N3.frac (3473727089628412377721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3473727089628412377721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3473727089628412377721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082F01AtanP0 * (q11EdgeS005G026082F01AtanDown ^ 2)) = q11EdgeS005G026082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082F01AtanDown ^ 2) 0 q11EdgeS005G026082F01AtanP0 q11EdgeS005G026082F01AtanP1 q11EdgeS005G026082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4d05f92400459fcd : q11EdgeS005G026082F01AtanP2 = N3.frac (12066779893218280120499577684810960777153841) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G026082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082F01AtanP2_exact : (q11EdgeS005G026082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G026082F01AtanP2 := by
  have hBridge1 : q11EdgeS005G026082F01AtanP2 = N3.frac (12066779893218280120499577684810960777153841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4d05f92400459fcd
  have hBridge2 : q11EdgeS005G026082F01AtanP1 = N3.frac (3473727089628412377721) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2be5711ccd3464b1
  have hBridge3 : q11EdgeS005G026082F01AtanDown = N3.frac (-58938332939) (1099511627776) := by simp only [q11EdgeS005G026082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-58938332939 : Int) * (-58938332939 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3473727089628412377721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G026082F01AtanDown * q11EdgeS005G026082F01AtanDown) = N3.frac (3473727089628412377721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082F01AtanDown ^ 2) = (q11EdgeS005G026082F01AtanDown * q11EdgeS005G026082F01AtanDown) := pow_two q11EdgeS005G026082F01AtanDown
  have hBridge10 : (q11EdgeS005G026082F01AtanDown ^ 2) = N3.frac (3473727089628412377721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3473727089628412377721 : Int) * (3473727089628412377721 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (12066779893218280120499577684810960777153841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G026082F01AtanP1 * (q11EdgeS005G026082F01AtanDown ^ 2)) = N3.frac (12066779893218280120499577684810960777153841) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12066779893218280120499577684810960777153841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (12066779893218280120499577684810960777153841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082F01AtanP1 * (q11EdgeS005G026082F01AtanDown ^ 2)) = q11EdgeS005G026082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082F01AtanDown ^ 2) 1 q11EdgeS005G026082F01AtanP1 q11EdgeS005G026082F01AtanP2 q11EdgeS005G026082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7de88f4eefa354af : q11EdgeS005G026082F01AtanP3 = N3.frac (41916700199655780888702821110173104303004197970472564237817976361) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G026082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082F01AtanP3_exact : (q11EdgeS005G026082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G026082F01AtanP3 := by
  have hBridge1 : q11EdgeS005G026082F01AtanP3 = N3.frac (41916700199655780888702821110173104303004197970472564237817976361) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7de88f4eefa354af
  have hBridge2 : q11EdgeS005G026082F01AtanP2 = N3.frac (12066779893218280120499577684810960777153841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4d05f92400459fcd
  have hBridge3 : q11EdgeS005G026082F01AtanDown = N3.frac (-58938332939) (1099511627776) := by simp only [q11EdgeS005G026082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-58938332939 : Int) * (-58938332939 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3473727089628412377721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G026082F01AtanDown * q11EdgeS005G026082F01AtanDown) = N3.frac (3473727089628412377721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082F01AtanDown ^ 2) = (q11EdgeS005G026082F01AtanDown * q11EdgeS005G026082F01AtanDown) := pow_two q11EdgeS005G026082F01AtanDown
  have hBridge10 : (q11EdgeS005G026082F01AtanDown ^ 2) = N3.frac (3473727089628412377721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12066779893218280120499577684810960777153841 : Int) * (3473727089628412377721 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (41916700199655780888702821110173104303004197970472564237817976361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G026082F01AtanP2 * (q11EdgeS005G026082F01AtanDown ^ 2)) = N3.frac (41916700199655780888702821110173104303004197970472564237817976361) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (41916700199655780888702821110173104303004197970472564237817976361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (41916700199655780888702821110173104303004197970472564237817976361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082F01AtanP2 * (q11EdgeS005G026082F01AtanDown ^ 2)) = q11EdgeS005G026082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082F01AtanDown ^ 2) 2 q11EdgeS005G026082F01AtanP2 q11EdgeS005G026082F01AtanP3 q11EdgeS005G026082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c1b29c8c9b58886a : q11EdgeS005G026082F01AtanP4 = N3.frac (145607176991376967787219488455142096177772539947703973014270209379050449762812581053281) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G026082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082F01AtanP4_exact : (q11EdgeS005G026082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G026082F01AtanP4 := by
  have hBridge1 : q11EdgeS005G026082F01AtanP4 = N3.frac (145607176991376967787219488455142096177772539947703973014270209379050449762812581053281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c1b29c8c9b58886a
  have hBridge2 : q11EdgeS005G026082F01AtanP3 = N3.frac (41916700199655780888702821110173104303004197970472564237817976361) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7de88f4eefa354af
  have hBridge3 : q11EdgeS005G026082F01AtanDown = N3.frac (-58938332939) (1099511627776) := by simp only [q11EdgeS005G026082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-58938332939 : Int) * (-58938332939 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3473727089628412377721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G026082F01AtanDown * q11EdgeS005G026082F01AtanDown) = N3.frac (3473727089628412377721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082F01AtanDown ^ 2) = (q11EdgeS005G026082F01AtanDown * q11EdgeS005G026082F01AtanDown) := pow_two q11EdgeS005G026082F01AtanDown
  have hBridge10 : (q11EdgeS005G026082F01AtanDown ^ 2) = N3.frac (3473727089628412377721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (41916700199655780888702821110173104303004197970472564237817976361 : Int) * (3473727089628412377721 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (145607176991376967787219488455142096177772539947703973014270209379050449762812581053281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G026082F01AtanP3 * (q11EdgeS005G026082F01AtanDown ^ 2)) = N3.frac (145607176991376967787219488455142096177772539947703973014270209379050449762812581053281) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (145607176991376967787219488455142096177772539947703973014270209379050449762812581053281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (145607176991376967787219488455142096177772539947703973014270209379050449762812581053281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082F01AtanP3 * (q11EdgeS005G026082F01AtanDown ^ 2)) = q11EdgeS005G026082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082F01AtanDown ^ 2) 3 q11EdgeS005G026082F01AtanP3 q11EdgeS005G026082F01AtanP4 q11EdgeS005G026082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4b0c1bcb7e7742c6 : q11EdgeS005G026082F01AtanP5 = N3.frac (505799595159265044719538408476351683572376985404668042150633520562245378178181295735453876573194347798352601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G026082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082F01AtanP5_exact : (q11EdgeS005G026082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G026082F01AtanP5 := by
  have hBridge1 : q11EdgeS005G026082F01AtanP5 = N3.frac (505799595159265044719538408476351683572376985404668042150633520562245378178181295735453876573194347798352601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4b0c1bcb7e7742c6
  have hBridge2 : q11EdgeS005G026082F01AtanP4 = N3.frac (145607176991376967787219488455142096177772539947703973014270209379050449762812581053281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c1b29c8c9b58886a
  have hBridge3 : q11EdgeS005G026082F01AtanDown = N3.frac (-58938332939) (1099511627776) := by simp only [q11EdgeS005G026082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-58938332939 : Int) * (-58938332939 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3473727089628412377721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G026082F01AtanDown * q11EdgeS005G026082F01AtanDown) = N3.frac (3473727089628412377721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082F01AtanDown ^ 2) = (q11EdgeS005G026082F01AtanDown * q11EdgeS005G026082F01AtanDown) := pow_two q11EdgeS005G026082F01AtanDown
  have hBridge10 : (q11EdgeS005G026082F01AtanDown ^ 2) = N3.frac (3473727089628412377721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (145607176991376967787219488455142096177772539947703973014270209379050449762812581053281 : Int) * (3473727089628412377721 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (505799595159265044719538408476351683572376985404668042150633520562245378178181295735453876573194347798352601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G026082F01AtanP4 * (q11EdgeS005G026082F01AtanDown ^ 2)) = N3.frac (505799595159265044719538408476351683572376985404668042150633520562245378178181295735453876573194347798352601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (505799595159265044719538408476351683572376985404668042150633520562245378178181295735453876573194347798352601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (505799595159265044719538408476351683572376985404668042150633520562245378178181295735453876573194347798352601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082F01AtanP4 * (q11EdgeS005G026082F01AtanDown ^ 2)) = q11EdgeS005G026082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082F01AtanDown ^ 2) 4 q11EdgeS005G026082F01AtanP4 q11EdgeS005G026082F01AtanP5 q11EdgeS005G026082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d3b6d6c86fcdfc8c : q11EdgeS005G026082F01AtanP6 = N3.frac (1757009755627822981417409925535296585972330528593471841865175036629091741945603598632960064018892945185312859259509088441154802321) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G026082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082F01AtanP6_exact : (q11EdgeS005G026082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G026082F01AtanP6 := by
  have hBridge1 : q11EdgeS005G026082F01AtanP6 = N3.frac (1757009755627822981417409925535296585972330528593471841865175036629091741945603598632960064018892945185312859259509088441154802321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d3b6d6c86fcdfc8c
  have hBridge2 : q11EdgeS005G026082F01AtanP5 = N3.frac (505799595159265044719538408476351683572376985404668042150633520562245378178181295735453876573194347798352601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4b0c1bcb7e7742c6
  have hBridge3 : q11EdgeS005G026082F01AtanDown = N3.frac (-58938332939) (1099511627776) := by simp only [q11EdgeS005G026082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-58938332939 : Int) * (-58938332939 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3473727089628412377721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G026082F01AtanDown * q11EdgeS005G026082F01AtanDown) = N3.frac (3473727089628412377721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082F01AtanDown ^ 2) = (q11EdgeS005G026082F01AtanDown * q11EdgeS005G026082F01AtanDown) := pow_two q11EdgeS005G026082F01AtanDown
  have hBridge10 : (q11EdgeS005G026082F01AtanDown ^ 2) = N3.frac (3473727089628412377721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (505799595159265044719538408476351683572376985404668042150633520562245378178181295735453876573194347798352601 : Int) * (3473727089628412377721 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1757009755627822981417409925535296585972330528593471841865175036629091741945603598632960064018892945185312859259509088441154802321 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G026082F01AtanP5 * (q11EdgeS005G026082F01AtanDown ^ 2)) = N3.frac (1757009755627822981417409925535296585972330528593471841865175036629091741945603598632960064018892945185312859259509088441154802321) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1757009755627822981417409925535296585972330528593471841865175036629091741945603598632960064018892945185312859259509088441154802321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1757009755627822981417409925535296585972330528593471841865175036629091741945603598632960064018892945185312859259509088441154802321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082F01AtanP5 * (q11EdgeS005G026082F01AtanDown ^ 2)) = q11EdgeS005G026082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082F01AtanDown ^ 2) 5 q11EdgeS005G026082F01AtanP5 q11EdgeS005G026082F01AtanP6 q11EdgeS005G026082F01AtanP5_exact hBridge19
def q11EdgeS005G026082F01AtanSeries : QI := ⟨((-8279934619956137984694576254485613308445400193725413180106322873491100268429710736942178282189311154080547952363565717797430959533497639689617903414344568506771 : Rat) / (45045 * 2 ^ 520)), ((-8279934619815518103607876521375866497022396904342387274349510857549043154628657612553521613870378257494789156725342462240459979434252287873779098184295024195181 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G026082F01AtanShifted : QI := ⟨((6046842328966870450451791567262742629784300430396934913163637976478268249686995705599370512314551341176930952235669348939159791362465560109201235444658651857059036340364757213 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1209368465796056201472677041678448002365411934493433014288854816832090392908516922332645767362107018971998303353494893991541506007183968563301808009738103250857049168558689031 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS005G026082F01AtanPositive : QI := ⟨((3422906129896043184521916683894631689020474628292952297288701648502433037928423408189075422177870451325337061846075724890504337084762450518118946385984885577839934777870513401 : Rat) / (859165191650390625 * 2 ^ 520)), ((17114530649493626479594902000568996682412504448481791246629943670676353831218843376847180608814860292972104324416593921850500269440529506997207632194510996051469475154412975907 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G026082F01AtanValue : QI := ⟨((1276204867825 : Rat) / 1099511627776), ((1276204867827 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_5d9a44d279bb287e : q11EdgeS005G026082F01AtanSeries.lo = N3.frac (-8279934619956137984694576254485613308445400193725413180106322873491100268429710736942178282189311154080547952363565717797430959533497639689617903414344568506771) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G026082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_542e26112b9c1a91 : q11EdgeS005G026082F01AtanSeries.hi = N3.frac (-8279934619815518103607876521375866497022396904342387274349510857549043154628657612553521613870378257494789156725342462240459979434252287873779098184295024195181) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G026082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082F01AtanSeries_exact : atser q11EdgeS005G026082F01AtanRatio = q11EdgeS005G026082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G026082F01AtanRatio q11EdgeS005G026082F01AtanDown q11EdgeS005G026082F01AtanUp q11EdgeS005G026082F01AtanH0 q11EdgeS005G026082F01AtanP6 q11EdgeS005G026082F01AtanSeries
    q11EdgeS005G026082F01AtanDown_exact q11EdgeS005G026082F01AtanUp_exact q11EdgeS005G026082F01AtanH0_exact q11EdgeS005G026082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G026082F01AtanDown = N3.frac (-58938332939) (1099511627776) := by simp only [q11EdgeS005G026082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G026082F01AtanUp = N3.frac (-29469166469) (549755813888) := by simp only [q11EdgeS005G026082F01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G026082F01AtanH0 = N3.frac (8938940661567167513507447661637313194645640399556364166282877674028221991391213020870064829034355801708324895951942256299773) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e27ee8094f1efe36
  have hBridge7 : q11EdgeS005G026082F01AtanP6 = N3.frac (1757009755627822981417409925535296585972330528593471841865175036629091741945603598632960064018892945185312859259509088441154802321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d3b6d6c86fcdfc8c
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-58938332939 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G026082F01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-58938332939 : Int) * (8938940661567167513507447661637313194645640399556364166282877674028221991391213020870064829034355801708324895951942256299773 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-526846260833410640422286729937696982931442465993921979128709402406885261010816904823111836352140976110471517685598106045498891264122847 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G026082F01AtanDown * q11EdgeS005G026082F01AtanH0) = N3.frac (-526846260833410640422286729937696982931442465993921979128709402406885261010816904823111836352140976110471517685598106045498891264122847) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G026082F01AtanDown) = N3.frac (58938332939) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-58938332939) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (58938332939 : Int) * (1757009755627822981417409925535296585972330528593471841865175036629091741945603598632960064018892945185312859259509088441154802321 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (103555225954263659850534916322242507980147253735995902797771245058356929339965456523545925512236266789530246351914995656241178248833827951419 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G026082F01AtanDown) * q11EdgeS005G026082F01AtanP6) = N3.frac (103555225954263659850534916322242507980147253735995902797771245058356929339965456523545925512236266789530246351914995656241178248833827951419) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (103555225954263659850534916322242507980147253735995902797771245058356929339965456523545925512236266789530246351914995656241178248833827951419 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (103555225954263659850534916322242507980147253735995902797771245058356929339965456523545925512236266789530246351914995656241178248833827951419 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G026082F01AtanDown) * q11EdgeS005G026082F01AtanP6) / (13 : Rat)) = N3.frac (103555225954263659850534916322242507980147253735995902797771245058356929339965456523545925512236266789530246351914995656241178248833827951419) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-526846260833410640422286729937696982931442465993921979128709402406885261010816904823111836352140976110471517685598106045498891264122847 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (103555225954263659850534916322242507980147253735995902797771245058356929339965456523545925512236266789530246351914995656241178248833827951419 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-8279934619956137984694576254485613308445400193725413180106322873491100268429710736942178282189311154080547952363565717797430959533497639689617903414344568506771 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G026082F01AtanDown * q11EdgeS005G026082F01AtanH0) - (((-q11EdgeS005G026082F01AtanDown) * q11EdgeS005G026082F01AtanP6) / (13 : Rat))) = N3.frac (-8279934619956137984694576254485613308445400193725413180106322873491100268429710736942178282189311154080547952363565717797430959533497639689617903414344568506771) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-526846260833410640422286729937696982931442465993921979128709402406885261010816904823111836352140976110471517685598106045498891264122847 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (103555225954263659850534916322242507980147253735995902797771245058356929339965456523545925512236266789530246351914995656241178248833827951419 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-8279934619956137267056860391438450544238430080584832877685854483039493879874982482528657956228697445907284152566236866352823740762577741938252638995916865173101 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G026082F01AtanDown * q11EdgeS005G026082F01AtanH0) + (((-q11EdgeS005G026082F01AtanDown) * q11EdgeS005G026082F01AtanP6) / (13 : Rat))) = N3.frac (-8279934619956137267056860391438450544238430080584832877685854483039493879874982482528657956228697445907284152566236866352823740762577741938252638995916865173101) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-29469166469 : Int) * 1099511627776 - (-58938332939 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G026082F01AtanUp - q11EdgeS005G026082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-8279934619956137267056860391438450544238430080584832877685854483039493879874982482528657956228697445907284152566236866352823740762577741938252638995916865173101 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-8279934619815518103607876521375866497022396904342387274349510857549043154628657612553521613870378257494789156725342462240459979434252287873779098184295024195181 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G026082F01AtanDown * q11EdgeS005G026082F01AtanH0) + (((-q11EdgeS005G026082F01AtanDown) * q11EdgeS005G026082F01AtanP6) / (13 : Rat))) + (q11EdgeS005G026082F01AtanUp - q11EdgeS005G026082F01AtanDown)) = N3.frac (-8279934619815518103607876521375866497022396904342387274349510857549043154628657612553521613870378257494789156725342462240459979434252287873779098184295024195181) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G026082F01AtanSeries.lo = N3.frac (-8279934619956137984694576254485613308445400193725413180106322873491100268429710736942178282189311154080547952363565717797430959533497639689617903414344568506771) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5d9a44d279bb287e
  have hBridge53 : q11EdgeS005G026082F01AtanSeries.hi = N3.frac (-8279934619815518103607876521375866497022396904342387274349510857549043154628657612553521613870378257494789156725342462240459979434252287873779098184295024195181) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_542e26112b9c1a91
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-8279934619956137984694576254485613308445400193725413180106322873491100268429710736942178282189311154080547952363565717797430959533497639689617903414344568506771 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-8279934619956137984694576254485613308445400193725413180106322873491100268429710736942178282189311154080547952363565717797430959533497639689617903414344568506771 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G026082F01AtanDown * q11EdgeS005G026082F01AtanH0) - (((-q11EdgeS005G026082F01AtanDown) * q11EdgeS005G026082F01AtanP6) / (13 : Rat))) = q11EdgeS005G026082F01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-8279934619815518103607876521375866497022396904342387274349510857549043154628657612553521613870378257494789156725342462240459979434252287873779098184295024195181 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-8279934619815518103607876521375866497022396904342387274349510857549043154628657612553521613870378257494789156725342462240459979434252287873779098184295024195181 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G026082F01AtanDown * q11EdgeS005G026082F01AtanH0) + (((-q11EdgeS005G026082F01AtanDown) * q11EdgeS005G026082F01AtanP6) / (13 : Rat))) + (q11EdgeS005G026082F01AtanUp - q11EdgeS005G026082F01AtanDown)) = q11EdgeS005G026082F01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_ab5b618bc2d7050a : q11EdgeS005G026082F01AtanShifted.lo = N3.frac (6046842328966870450451791567262742629784300430396934913163637976478268249686995705599370512314551341176930952235669348939159791362465560109201235444658651857059036340364757213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G026082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_88a9730be8689ef9 : q11EdgeS005G026082F01AtanShifted.hi = N3.frac (1209368465796056201472677041678448002365411934493433014288854816832090392908516922332645767362107018971998303353494893991541506007183968563301808009738103250857049168558689031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G026082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082F01AtanShifted_exact : atanS q11EdgeS005G026082F01AtanReduced = q11EdgeS005G026082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G026082F01AtanReduced q11EdgeS005G026082F01AtanRatio q11EdgeS005G026082F01AtanIndex q11EdgeS005G026082F01AtanSeries q11EdgeS005G026082F01AtanShifted
    q11EdgeS005G026082F01AtanIndex_exact q11EdgeS005G026082F01AtanRatio_exact q11EdgeS005G026082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G026082F01AtanSeries.lo = N3.frac (-8279934619956137984694576254485613308445400193725413180106322873491100268429710736942178282189311154080547952363565717797430959533497639689617903414344568506771) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5d9a44d279bb287e
  have hBridge9 : q11EdgeS005G026082F01AtanSeries.hi = N3.frac (-8279934619815518103607876521375866497022396904342387274349510857549043154628657612553521613870378257494789156725342462240459979434252287873779098184295024195181) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_542e26112b9c1a91
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-8279934619956137984694576254485613308445400193725413180106322873491100268429710736942178282189311154080547952363565717797430959533497639689617903414344568506771 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (6046842328966870450451791567262742629784300430396934913163637976478268249686995705599370512314551341176930952235669348939159791362465560109201235444658651857059036340364757213 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G026082F01AtanSeries.lo) = N3.frac (6046842328966870450451791567262742629784300430396934913163637976478268249686995705599370512314551341176930952235669348939159791362465560109201235444658651857059036340364757213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-8279934619815518103607876521375866497022396904342387274349510857549043154628657612553521613870378257494789156725342462240459979434252287873779098184295024195181 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1209368465796056201472677041678448002365411934493433014288854816832090392908516922332645767362107018971998303353494893991541506007183968563301808009738103250857049168558689031 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G026082F01AtanSeries.hi) = N3.frac (1209368465796056201472677041678448002365411934493433014288854816832090392908516922332645767362107018971998303353494893991541506007183968563301808009738103250857049168558689031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G026082F01AtanShifted.lo = N3.frac (6046842328966870450451791567262742629784300430396934913163637976478268249686995705599370512314551341176930952235669348939159791362465560109201235444658651857059036340364757213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ab5b618bc2d7050a
  have hBridge21 : q11EdgeS005G026082F01AtanShifted.hi = N3.frac (1209368465796056201472677041678448002365411934493433014288854816832090392908516922332645767362107018971998303353494893991541506007183968563301808009738103250857049168558689031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_88a9730be8689ef9
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (6046842328966870450451791567262742629784300430396934913163637976478268249686995705599370512314551341176930952235669348939159791362465560109201235444658651857059036340364757213 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (6046842328966870450451791567262742629784300430396934913163637976478268249686995705599370512314551341176930952235669348939159791362465560109201235444658651857059036340364757213 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G026082F01AtanSeries.lo) = q11EdgeS005G026082F01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1209368465796056201472677041678448002365411934493433014288854816832090392908516922332645767362107018971998303353494893991541506007183968563301808009738103250857049168558689031 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1209368465796056201472677041678448002365411934493433014288854816832090392908516922332645767362107018971998303353494893991541506007183968563301808009738103250857049168558689031 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G026082F01AtanSeries.hi) = q11EdgeS005G026082F01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G026082F01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_321023aeb104ecdb : q11EdgeS005G026082F01AtanPositive.lo = N3.frac (3422906129896043184521916683894631689020474628292952297288701648502433037928423408189075422177870451325337061846075724890504337084762450518118946385984885577839934777870513401) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G026082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7c270a4f35256c57 : q11EdgeS005G026082F01AtanPositive.hi = N3.frac (17114530649493626479594902000568996682412504448481791246629943670676353831218843376847180608814860292972104324416593921850500269440529506997207632194510996051469475154412975907) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G026082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082F01AtanPositive_exact : atanP q11EdgeS005G026082F01AtanMagnitude = q11EdgeS005G026082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G026082F01AtanMagnitude q11EdgeS005G026082F01AtanReduced q11EdgeS005G026082F01AtanShifted q11EdgeS005G026082F01AtanPositive
    q11EdgeS005G026082F01AtanReduced_exact q11EdgeS005G026082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G026082F01AtanMagnitude = N3.frac (19139255998288449606589) (8320674243725000000000) := by simp only [q11EdgeS005G026082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (8320674243725000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 8320674243725000000000 < (19139255998288449606589 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G026082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G026082F01AtanShifted.lo = N3.frac (6046842328966870450451791567262742629784300430396934913163637976478268249686995705599370512314551341176930952235669348939159791362465560109201235444658651857059036340364757213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ab5b618bc2d7050a
  have hBridge24 : q11EdgeS005G026082F01AtanShifted.hi = N3.frac (1209368465796056201472677041678448002365411934493433014288854816832090392908516922332645767362107018971998303353494893991541506007183968563301808009738103250857049168558689031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_88a9730be8689ef9
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) - (1209368465796056201472677041678448002365411934493433014288854816832090392908516922332645767362107018971998303353494893991541506007183968563301808009738103250857049168558689031 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (3422906129896043184521916683894631689020474628292952297288701648502433037928423408189075422177870451325337061846075724890504337084762450518118946385984885577839934777870513401 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G026082F01AtanShifted.hi) = N3.frac (3422906129896043184521916683894631689020474628292952297288701648502433037928423408189075422177870451325337061846075724890504337084762450518118946385984885577839934777870513401) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (6046842328966870450451791567262742629784300430396934913163637976478268249686995705599370512314551341176930952235669348939159791362465560109201235444658651857059036340364757213 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (17114530649493626479594902000568996682412504448481791246629943670676353831218843376847180608814860292972104324416593921850500269440529506997207632194510996051469475154412975907 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G026082F01AtanShifted.lo) = N3.frac (17114530649493626479594902000568996682412504448481791246629943670676353831218843376847180608814860292972104324416593921850500269440529506997207632194510996051469475154412975907) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G026082F01AtanPositive.lo = N3.frac (3422906129896043184521916683894631689020474628292952297288701648502433037928423408189075422177870451325337061846075724890504337084762450518118946385984885577839934777870513401) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_321023aeb104ecdb
  have hBridge46 : q11EdgeS005G026082F01AtanPositive.hi = N3.frac (17114530649493626479594902000568996682412504448481791246629943670676353831218843376847180608814860292972104324416593921850500269440529506997207632194510996051469475154412975907) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7c270a4f35256c57
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (3422906129896043184521916683894631689020474628292952297288701648502433037928423408189075422177870451325337061846075724890504337084762450518118946385984885577839934777870513401 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (3422906129896043184521916683894631689020474628292952297288701648502433037928423408189075422177870451325337061846075724890504337084762450518118946385984885577839934777870513401 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G026082F01AtanShifted.hi) = q11EdgeS005G026082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (17114530649493626479594902000568996682412504448481791246629943670676353831218843376847180608814860292972104324416593921850500269440529506997207632194510996051469475154412975907 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (17114530649493626479594902000568996682412504448481791246629943670676353831218843376847180608814860292972104324416593921850500269440529506997207632194510996051469475154412975907 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G026082F01AtanShifted.lo) = q11EdgeS005G026082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G026082F01AtanValue_exact : atanI q11EdgeS005G026082F01AtanArgument = q11EdgeS005G026082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G026082F01AtanArgument q11EdgeS005G026082F01AtanMagnitude q11EdgeS005G026082F01AtanPositive q11EdgeS005G026082F01AtanValue
    q11EdgeS005G026082F01AtanMagnitude_exact q11EdgeS005G026082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G026082F01AtanArgument = N3.frac (19139255998288449606589) (8320674243725000000000) := by simp only [q11EdgeS005G026082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (8320674243725000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 8320674243725000000000 ≤ (19139255998288449606589 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G026082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G026082F01AtanPositive.lo = N3.frac (3422906129896043184521916683894631689020474628292952297288701648502433037928423408189075422177870451325337061846075724890504337084762450518118946385984885577839934777870513401) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_321023aeb104ecdb
  have hBridge10 : q11EdgeS005G026082F01AtanPositive.hi = N3.frac (17114530649493626479594902000568996682412504448481791246629943670676353831218843376847180608814860292972104324416593921850500269440529506997207632194510996051469475154412975907) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7c270a4f35256c57
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1276204867825 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (3422906129896043184521916683894631689020474628292952297288701648502433037928423408189075422177870451325337061846075724890504337084762450518118946385984885577839934777870513401 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 443293659522494235330467384764689678016012694698849758723493180212004205587781011891794956113968221162401762982572960567093069480142090733345058260608561594081172486331826176 rfl
  have hInt13 : (3422906129896043184521916683894631689020474628292952297288701648502433037928423408189075422177870451325337061846075724890504337084762450518118946385984885577839934777870513401 : Int) * 1099511627776 < ((1276204867825 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2505703939131139975364415213107294398215960124581347310122004013305802731593190294602543070062438834014832050747945907405110756942046059868398612244660276805918827513668173823 rfl
  have hBridge14 : (rdn q11EdgeS005G026082F01AtanPositive.lo) = N3.frac (1276204867825) 1099511627776 := root129_rdn_cert (1276204867825 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1276204867827 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (17114530649493626479594902000568996682412504448481791246629943670676353831218843376847180608814860292972104324416593921850500269440529506997207632194510996051469475154412975907 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2216543644654740557801686098508577123513001952315798305312548623827591126714161425153264883608837418104285145103640667182811003850228649293925586539544711805000089241839992831 rfl
  have hInt17 : (17114530649493626479594902000568996682412504448481791246629943670676353831218843376847180608814860292972104324416593921850500269440529506997207632194510996051469475154412975907 : Int) * 1099511627776 ≤ (1276204867827 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12528444348613430495672726890851343257646862144085187038914937343761443559190695107318425247273197857781883923548953672678208128260712103714792765986799480194999910758160007168 rfl
  have hBridge18 : (rup q11EdgeS005G026082F01AtanPositive.hi) = N3.frac (1276204867827) 1099511627776 := root129_rup_cert (1276204867827 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G026082F01AtanValue.lo = N3.frac (1276204867825) (1099511627776) := by simp only [q11EdgeS005G026082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G026082F01AtanValue.hi = N3.frac (1276204867827) (1099511627776) := by simp only [q11EdgeS005G026082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1276204867825 : Int) * 1099511627776 = (1276204867825 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G026082F01AtanPositive.lo) = q11EdgeS005G026082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1276204867827 : Int) * 1099511627776 = (1276204867827 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G026082F01AtanPositive.hi) = q11EdgeS005G026082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G026082F01 : EV := ⟨⟨((131502628519 : Rat) / 1099511627776), ((131502628529 : Rat) / 1099511627776)⟩, ⟨((1251691945279 : Rat) / 2199023255552), ((1251691945289 : Rat) / 2199023255552)⟩, ⟨((1276204867825 : Rat) / 1099511627776), ((1276204867827 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G026082F01AtU_exact : edge q11EdgeS005G026082F01U q11EdgeS005G026082Y = q11EdgeS005G026082F01 := by
  refine q11Edge082_exact q11EdgeS005G026082F01U q11EdgeS005G026082Y q11EdgeS005G026082F01LogArgument q11EdgeS005G026082F01AtanArgument q11EdgeS005G026082F01LogValue q11EdgeS005G026082F01AtanValue q11EdgeS005G026082F01
    q11EdgeS005G026082F01LogArgument_exact q11EdgeS005G026082F01AtanArgument_exact q11EdgeS005G026082F01LogValue_exact q11EdgeS005G026082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G026082F01U = N3.frac (19139255998288449606589) (11811754332707400805000) := by simp only [q11EdgeS005G026082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (1 : Int) := by decide +kernel
  have hInt17 : 0 < (11811754332707400805000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 11811754332707400805000 ≤ (19139255998288449606589 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G026082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (2362350866541480161 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 2362350866541480161 ≤ (1664134848745000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G026082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G026082F01LogValue.lo = N3.frac (1251691945279) (1099511627776) := by simp only [q11EdgeS005G026082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G026082F01LogValue.hi = N3.frac (1251691945289) (1099511627776) := by simp only [q11EdgeS005G026082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (1251691945279 : Int) * (2199023255552 : Int) = (1251691945279 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082F01LogValue.lo) = N3.frac (1251691945279) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (1251691945289 : Int) * (2199023255552 : Int) = (1251691945289 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082F01LogValue.hi) = N3.frac (1251691945289) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G026082F01AtanValue.lo = N3.frac (1276204867825) (1099511627776) := by simp only [q11EdgeS005G026082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G026082F01AtanValue.hi = N3.frac (1276204867827) (1099511627776) := by simp only [q11EdgeS005G026082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((1251691945279 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-947331310273 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082F01LogValue.lo) - (1 : Rat)) = N3.frac (-947331310273) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (25974322466490669872455205519360000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (19139255998288449606589 : Int) * (-947331310273 : Int) * (25974322466490669872455205519360000 : Int) = (-18131216462508971611211688744188797 : Int) * 11811754332707400805000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G026082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082F01LogValue.lo) - (1 : Rat))) = N3.frac (-18131216462508971611211688744188797) (25974322466490669872455205519360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (40584878853891671675711258624 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (1664134848745000000 : Int) * (1276204867825 : Int) * (40584878853891671675711258624 : Int) = (33184015541962329564525390625 : Int) * 2362350866541480161 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G026082Y * q11EdgeS005G026082F01AtanValue.lo) = N3.frac (33184015541962329564525390625) (40584878853891671675711258624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (25974322466490669872455205519360000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (40584878853891671675711258624 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (25974322466490669872455205519360000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-18131216462508971611211688744188797 : Int) * 40584878853891671675711258624 + (33184015541962329564525390625 : Int) * 25974322466490669872455205519360000) * (25974322466490669872455205519360000 : Int) = (3106553484346919310084561255811203 : Int) * 25974322466490669872455205519360000 * 40584878853891671675711258624 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G026082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G026082Y * q11EdgeS005G026082F01AtanValue.lo)) = N3.frac (3106553484346919310084561255811203) (25974322466490669872455205519360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((1251691945289 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-947331310263 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082F01LogValue.hi) - (1 : Rat)) = N3.frac (-947331310263) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (25974322466490669872455205519360000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (19139255998288449606589 : Int) * (-947331310263 : Int) * (25974322466490669872455205519360000 : Int) = (-18131216462317579051228804248122907 : Int) * 11811754332707400805000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G026082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082F01LogValue.hi) - (1 : Rat))) = N3.frac (-18131216462317579051228804248122907) (25974322466490669872455205519360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (40584878853891671675711258624 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (1664134848745000000 : Int) * (1276204867827 : Int) * (40584878853891671675711258624 : Int) = (33184015542014333778548671875 : Int) * 2362350866541480161 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G026082Y * q11EdgeS005G026082F01AtanValue.hi) = N3.frac (33184015542014333778548671875) (40584878853891671675711258624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (25974322466490669872455205519360000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (40584878853891671675711258624 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (25974322466490669872455205519360000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-18131216462317579051228804248122907 : Int) * 40584878853891671675711258624 + (33184015542014333778548671875 : Int) * 25974322466490669872455205519360000) * (25974322466490669872455205519360000 : Int) = (3106553484571594567042345751877093 : Int) * 25974322466490669872455205519360000 * 40584878853891671675711258624 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G026082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G026082Y * q11EdgeS005G026082F01AtanValue.hi)) = N3.frac (3106553484571594567042345751877093) (25974322466490669872455205519360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (25974322466490669872455205519360000 : Nat) := by decide +kernel
  have hInt79 : (131502628519 : Int) * 25974322466490669872455205519360000 ≤ (3106553484346919310084561255811203 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (3106553484346919310084561255811203 : Int) * 1099511627776 < ((131502628519 : Int)+1) * 25974322466490669872455205519360000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G026082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G026082Y * q11EdgeS005G026082F01AtanValue.lo))) = N3.frac (131502628519) 1099511627776 := root129_rdn_cert (131502628519 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (25974322466490669872455205519360000 : Nat) := by decide +kernel
  have hInt83 : ((131502628529 : Int)-1) * 25974322466490669872455205519360000 < (3106553484571594567042345751877093 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (3106553484571594567042345751877093 : Int) * 1099511627776 ≤ (131502628529 : Int) * 25974322466490669872455205519360000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G026082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G026082Y * q11EdgeS005G026082F01AtanValue.hi))) = N3.frac (131502628529) 1099511627776 := root129_rup_cert (131502628529 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G026082F01.g.lo = N3.frac (131502628519) (1099511627776) := by simp only [q11EdgeS005G026082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (131502628519 : Int) * 1099511627776 = (131502628519 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G026082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G026082Y * q11EdgeS005G026082F01AtanValue.lo))) = q11EdgeS005G026082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G026082F01.g.hi = N3.frac (131502628529) (1099511627776) := by simp only [q11EdgeS005G026082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (131502628529 : Int) * 1099511627776 = (131502628529 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G026082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G026082Y * q11EdgeS005G026082F01AtanValue.hi))) = q11EdgeS005G026082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G026082F01.l.lo = N3.frac (1251691945279) (2199023255552) := by simp only [q11EdgeS005G026082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1251691945279 : Int) * 2199023255552 = (1251691945279 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082F01LogValue.lo) = q11EdgeS005G026082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G026082F01.l.hi = N3.frac (1251691945289) (2199023255552) := by simp only [q11EdgeS005G026082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1251691945289 : Int) * 2199023255552 = (1251691945289 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082F01LogValue.hi) = q11EdgeS005G026082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G026082F01.a.lo = N3.frac (1276204867825) (1099511627776) := by simp only [q11EdgeS005G026082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1276204867825 : Int) * 1099511627776 = (1276204867825 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G026082F01AtanValue.lo = q11EdgeS005G026082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G026082F01.a.hi = N3.frac (1276204867827) (1099511627776) := by simp only [q11EdgeS005G026082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (1276204867827 : Int) * 1099511627776 = (1276204867827 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G026082F01AtanValue.hi = q11EdgeS005G026082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G026082F01_exact : edge (q11EdgeS005G026082X + frequencyEdge 1) q11EdgeS005G026082Y = q11EdgeS005G026082F01 := by
  rw [q11EdgeS005G026082F01U_exact]
  exact q11EdgeS005G026082F01AtU_exact

end Li2Lean.P0.Q11Data
end
