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

def q11EdgeS005G026082F04U : Rat := ((54574518996410652021589 : Rat) / 11811754332707400805000)
def q11EdgeS005G026082F04LogArgument : Rat := ((3047611743559775721823953625292123132522084921 : Rat) / 139517540416232055270338490418914648025000000)
def q11EdgeS005G026082F04AtanArgument : Rat := ((54574518996410652021589 : Rat) / 8320674243725000000000)
theorem q11EdgeS005G026082F04U_exact : q11EdgeS005G026082X + frequencyEdge 4 = q11EdgeS005G026082F04U := by
  have hBridge1 : q11EdgeS005G026082X = N3.frac (1421624499227348399089) (11811754332707400805000) := by simp only [q11EdgeS005G026082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1421624499227348399089 : Int) * 2 + (9 : Int) * 11811754332707400805000) * (11811754332707400805000 : Int) = (54574518996410652021589 : Int) * 11811754332707400805000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G026082X + frequencyEdge 4) = N3.frac (54574518996410652021589) (11811754332707400805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G026082F04U = N3.frac (54574518996410652021589) (11811754332707400805000) := by simp only [q11EdgeS005G026082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (54574518996410652021589 : Int) * 11811754332707400805000 = (54574518996410652021589 : Int) * 11811754332707400805000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G026082X + frequencyEdge 4) = q11EdgeS005G026082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G026082F04LogArgument_exact : q11EdgeS005G026082F04U ^ 2 + q11EdgeS005G026082Y ^ 2 = q11EdgeS005G026082F04LogArgument := by
  have hBridge1 : q11EdgeS005G026082F04U = N3.frac (54574518996410652021589) (11811754332707400805000) := by simp only [q11EdgeS005G026082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (139517540416232055270338490418914648025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (54574518996410652021589 : Int) * (54574518996410652021589 : Int) * (139517540416232055270338490418914648025000000 : Int) = (2978378123689587121122078000292123132522084921 : Int) * 11811754332707400805000 * 11811754332707400805000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082F04U * q11EdgeS005G026082F04U) = N3.frac (2978378123689587121122078000292123132522084921) (139517540416232055270338490418914648025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082F04U ^ 2) = (q11EdgeS005G026082F04U * q11EdgeS005G026082F04U) := pow_two q11EdgeS005G026082F04U
  have hBridge8 : (q11EdgeS005G026082F04U ^ 2) = N3.frac (2978378123689587121122078000292123132522084921) (139517540416232055270338490418914648025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((2978378123689587121122078000292123132522084921 : Int) * 5580701616649282210813539616756585921 + (2769344794807544028075025000000000000 : Int) * 139517540416232055270338490418914648025000000) * (139517540416232055270338490418914648025000000 : Int) = (3047611743559775721823953625292123132522084921 : Int) * 139517540416232055270338490418914648025000000 * 5580701616649282210813539616756585921 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G026082F04U ^ 2) + (q11EdgeS005G026082Y ^ 2)) = N3.frac (3047611743559775721823953625292123132522084921) (139517540416232055270338490418914648025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G026082F04LogArgument = N3.frac (3047611743559775721823953625292123132522084921) (139517540416232055270338490418914648025000000) := by simp only [q11EdgeS005G026082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (139517540416232055270338490418914648025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (139517540416232055270338490418914648025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3047611743559775721823953625292123132522084921 : Int) * 139517540416232055270338490418914648025000000 = (3047611743559775721823953625292123132522084921 : Int) * 139517540416232055270338490418914648025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G026082F04U ^ 2) + (q11EdgeS005G026082Y ^ 2)) = q11EdgeS005G026082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G026082F04AtanArgument_exact : q11EdgeS005G026082F04U / q11EdgeS005G026082Y = q11EdgeS005G026082F04AtanArgument := by
  have hBridge1 : q11EdgeS005G026082F04U = N3.frac (54574518996410652021589) (11811754332707400805000) := by simp only [q11EdgeS005G026082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082Y = N3.frac (1664134848745000000) (2362350866541480161) := by simp only [q11EdgeS005G026082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1664134848745000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (54574518996410652021589 : Int) * 2362350866541480161 * (8320674243725000000000 : Int) = (54574518996410652021589 : Int) * 11811754332707400805000 * (1664134848745000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082F04U / q11EdgeS005G026082Y) = N3.frac (54574518996410652021589) (8320674243725000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G026082F04AtanArgument = N3.frac (54574518996410652021589) (8320674243725000000000) := by simp only [q11EdgeS005G026082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (54574518996410652021589 : Int) * 8320674243725000000000 = (54574518996410652021589 : Int) * 8320674243725000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G026082F04U / q11EdgeS005G026082Y) = q11EdgeS005G026082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G026082F04LogK : Int := 5
def q11EdgeS005G026082F04LogDown : Rat := ((750551807633 : Rat) / 1099511627776)
def q11EdgeS005G026082F04LogUp : Rat := ((375275903817 : Rat) / 549755813888)
def q11EdgeS005G026082F04LogY : Rat := ((-348959820143 : Rat) / 1850063435409)
theorem q11EdgeS005G026082F04LogK_exact : logRed q11EdgeS005G026082F04LogArgument = q11EdgeS005G026082F04LogK := by
  have hBridge1 : q11EdgeS005G026082F04LogArgument = N3.frac (3047611743559775721823953625292123132522084921) (139517540416232055270338490418914648025000000) := by simp only [q11EdgeS005G026082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (139517540416232055270338490418914648025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-63621671020024954129617574686347755985406519 : Int) * 3047611743559775721823953625292123132522084921 + (1389747491011289696527863578756468225639444305 : Int) * 139517540416232055270338490418914648025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G026082F04LogArgument.num = (3047611743559775721823953625292123132522084921 : Int) ∧ q11EdgeS005G026082F04LogArgument.den = (139517540416232055270338490418914648025000000 : Nat) := N3.canonical hInt2 (-63621671020024954129617574686347755985406519) (1389747491011289696527863578756468225639444305) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 151 ≤ 3047611743559775721823953625292123132522084921 := by decide +kernel
  have hInt6 : (3047611743559775721823953625292123132522084921 : Nat) < 2 ^ (151 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 3047611743559775721823953625292123132522084921 = 151 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 146 ≤ 139517540416232055270338490418914648025000000 := by decide +kernel
  have hInt9 : (139517540416232055270338490418914648025000000 : Nat) < 2 ^ (146 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 139517540416232055270338490418914648025000000 = 146 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (139517540416232055270338490418914648025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4464561293319425768650831693405268736800000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3047611743559775721823953625292123132522084921 : Int) * 1 * (4464561293319425768650831693405268736800000000 : Int) = (3047611743559775721823953625292123132522084921 : Int) * 139517540416232055270338490418914648025000000 * (32 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G026082F04LogArgument / pow2z (5 : Int)) = N3.frac (3047611743559775721823953625292123132522084921) (4464561293319425768650831693405268736800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (4464561293319425768650831693405268736800000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (3047611743559775721823953625292123132522084921 : Int) * 3 ≤ (4 : Int) * 4464561293319425768650831693405268736800000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G026082F04LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (4464561293319425768650831693405268736800000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 4464561293319425768650831693405268736800000000 ≤ (3047611743559775721823953625292123132522084921 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G026082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (151 : Int) - 146 = 5 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G026082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G026082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3047611743559775721823953625292123132522084921 : Int) - (Nat.log2 139517540416232055270338490418914648025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G026082F04LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS005G026082F04LogDown_exact : rdn (q11EdgeS005G026082F04LogArgument / pow2z q11EdgeS005G026082F04LogK) = q11EdgeS005G026082F04LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G026082F04LogK = pow2z (5 : Int) := by simp only [q11EdgeS005G026082F04LogK]
  have hBridge8 : pow2z q11EdgeS005G026082F04LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082F04LogArgument = N3.frac (3047611743559775721823953625292123132522084921) (139517540416232055270338490418914648025000000) := by simp only [q11EdgeS005G026082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (139517540416232055270338490418914648025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4464561293319425768650831693405268736800000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3047611743559775721823953625292123132522084921 : Int) * 1 * (4464561293319425768650831693405268736800000000 : Int) = (3047611743559775721823953625292123132522084921 : Int) * 139517540416232055270338490418914648025000000 * (32 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082F04LogArgument / pow2z q11EdgeS005G026082F04LogK) = N3.frac (3047611743559775721823953625292123132522084921) (4464561293319425768650831693405268736800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (4464561293319425768650831693405268736800000000 : Nat) := by decide +kernel
  have hInt17 : (750551807633 : Int) * 4464561293319425768650831693405268736800000000 ≤ (3047611743559775721823953625292123132522084921 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (3047611743559775721823953625292123132522084921 : Int) * 1099511627776 < ((750551807633 : Int)+1) * 4464561293319425768650831693405268736800000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G026082F04LogArgument / pow2z q11EdgeS005G026082F04LogK)) = N3.frac (750551807633) 1099511627776 := root129_rdn_cert (750551807633 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G026082F04LogDown = N3.frac (750551807633) (1099511627776) := by simp only [q11EdgeS005G026082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (750551807633 : Int) * 1099511627776 = (750551807633 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G026082F04LogArgument / pow2z q11EdgeS005G026082F04LogK)) = q11EdgeS005G026082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G026082F04LogUp_exact : rup (q11EdgeS005G026082F04LogArgument / pow2z q11EdgeS005G026082F04LogK) = q11EdgeS005G026082F04LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G026082F04LogK = pow2z (5 : Int) := by simp only [q11EdgeS005G026082F04LogK]
  have hBridge8 : pow2z q11EdgeS005G026082F04LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082F04LogArgument = N3.frac (3047611743559775721823953625292123132522084921) (139517540416232055270338490418914648025000000) := by simp only [q11EdgeS005G026082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (139517540416232055270338490418914648025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4464561293319425768650831693405268736800000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3047611743559775721823953625292123132522084921 : Int) * 1 * (4464561293319425768650831693405268736800000000 : Int) = (3047611743559775721823953625292123132522084921 : Int) * 139517540416232055270338490418914648025000000 * (32 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082F04LogArgument / pow2z q11EdgeS005G026082F04LogK) = N3.frac (3047611743559775721823953625292123132522084921) (4464561293319425768650831693405268736800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (4464561293319425768650831693405268736800000000 : Nat) := by decide +kernel
  have hInt17 : ((750551807634 : Int)-1) * 4464561293319425768650831693405268736800000000 < (3047611743559775721823953625292123132522084921 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (3047611743559775721823953625292123132522084921 : Int) * 1099511627776 ≤ (750551807634 : Int) * 4464561293319425768650831693405268736800000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G026082F04LogArgument / pow2z q11EdgeS005G026082F04LogK)) = N3.frac (750551807634) 1099511627776 := root129_rup_cert (750551807634 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G026082F04LogUp = N3.frac (375275903817) (549755813888) := by simp only [q11EdgeS005G026082F04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (750551807634 : Int) * 549755813888 = (375275903817 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G026082F04LogArgument / pow2z q11EdgeS005G026082F04LogK)) = q11EdgeS005G026082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G026082F04LogY_exact : logCoordinate q11EdgeS005G026082F04LogDown = q11EdgeS005G026082F04LogY := by
  have hBridge1 : q11EdgeS005G026082F04LogDown = N3.frac (750551807633) (1099511627776) := by simp only [q11EdgeS005G026082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((750551807633 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-348959820143 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G026082F04LogDown - (1 : Rat)) = N3.frac (-348959820143) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((750551807633 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1850063435409 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G026082F04LogDown + (1 : Rat)) = N3.frac (1850063435409) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1850063435409 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1850063435409 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-348959820143 : Int) * 1099511627776 * (1850063435409 : Int) = (-348959820143 : Int) * 1099511627776 * (1850063435409 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G026082F04LogDown - (1 : Rat)) / (q11EdgeS005G026082F04LogDown + (1 : Rat))) = N3.frac (-348959820143) (1850063435409) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G026082F04LogDown = ((q11EdgeS005G026082F04LogDown - (1 : Rat)) / (q11EdgeS005G026082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G026082F04LogDown = N3.frac (-348959820143) (1850063435409) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G026082F04LogY = N3.frac (-348959820143) (1850063435409) := by simp only [q11EdgeS005G026082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1850063435409 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1850063435409 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-348959820143 : Int) * 1850063435409 = (-348959820143 : Int) * 1850063435409 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G026082F04LogDown = q11EdgeS005G026082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G026082F04LogH0 : Rat := ((792403754395026957900106796835898730183989760607229232313371322542127429840093438613662631252382652203335574909308583390612 : Rat) / 782915602552719412882885432473117843064841621295257647235169773978099436304044525097420232978331871305287144208104436817335)
def q11EdgeS005G026082F04LogH1 : Rat := ((77916740696706113447976950934316097849944404648120421968971116366496103824697415551783802363904573 : Rat) / 228739784919082087514900924830542614402951963575391082411933627429234846314008319959356964553912535)
def q11EdgeS005G026082F04LogH2 : Rat := ((13715243330880471594465203588053946548220750711286629856281498112294848672 : Rat) / 66829539524095407347081265548129385935098671182722729128774474140739231735)
def q11EdgeS005G026082F04LogH3 : Rat := ((573748781869808897982987361771106802794168252785 : Rat) / 3905037643173939046963898908137123369878879130987)
def q11EdgeS005G026082F04LogH4 : Rat := ((130458041986797900477556 : Rat) / 1140911571679117038332427)
def q11EdgeS005G026082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G026082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G026082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G026082F04LogP1 : Rat := ((121772956074234908540449 : Rat) / 3422734715037351114997281)
def q11EdgeS005G026082F04LogP2 : Rat := ((14828652831057544508231062240496827879469121601 : Rat) / 11715112929521817140891696724411370109636637392961)
def q11EdgeS005G026082F04LogP3 : Rat := ((1805728889836449487560489733211938659600691896815718017522255008138849 : Rat) / 40097723714457244408248759328877631561059202709633637477264684484443539041)
def q11EdgeS005G026082F04LogP4 : Rat := ((219888944784030929630781399159788533952765958642256686595139443053736676501255903634524803201 : Rat) / 137243870951449252508940554898325568641771178145234649447160176457540907788404991975614178732347521)
def q11EdgeS005G026082F04LogP5 : Rat := ((26776526814395663601666615815383629137099030671988353909033844836871175759095567193272655910297098408719635873177249 : Rat) / 469749361531631647729731259483870705838904972777154588341101864386859661782426715058452139786999122783172286524862662090401)
def q11EdgeS005G026082F04LogP6 : Rat := ((3260656823589976329454092637737606663615747774169621165417474046985142585515450252191914285795602535906261202622839827410975235230863044801 : Rat) / 1607827447080946873699669420754105422188273003994880435099719000369051825853599238320806046807828662581447551286466681668085621174598606568891199681)
theorem q11EdgeS005G026082F04LogH6_exact : hsum (q11EdgeS005G026082F04LogY ^ 2) 6 0 = q11EdgeS005G026082F04LogH6 := by
  have hBridge1 : q11EdgeS005G026082F04LogY = N3.frac (-348959820143) (1850063435409) := by simp only [q11EdgeS005G026082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1850063435409 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1850063435409 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3422734715037351114997281 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-348959820143 : Int) * (-348959820143 : Int) * (3422734715037351114997281 : Int) = (121772956074234908540449 : Int) * 1850063435409 * 1850063435409 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082F04LogY * q11EdgeS005G026082F04LogY) = N3.frac (121772956074234908540449) (3422734715037351114997281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082F04LogY ^ 2) = (q11EdgeS005G026082F04LogY * q11EdgeS005G026082F04LogY) := pow_two q11EdgeS005G026082F04LogY
  have hBridge8 : (q11EdgeS005G026082F04LogY ^ 2) = N3.frac (121772956074234908540449) (3422734715037351114997281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082F04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G026082F04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G026082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G026082F04LogH5_exact : hsum (q11EdgeS005G026082F04LogY ^ 2) 5 1 = q11EdgeS005G026082F04LogH5 := by
  have hBridge1 : q11EdgeS005G026082F04LogY = N3.frac (-348959820143) (1850063435409) := by simp only [q11EdgeS005G026082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1850063435409 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1850063435409 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3422734715037351114997281 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-348959820143 : Int) * (-348959820143 : Int) * (3422734715037351114997281 : Int) = (121772956074234908540449 : Int) * 1850063435409 * 1850063435409 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082F04LogY * q11EdgeS005G026082F04LogY) = N3.frac (121772956074234908540449) (3422734715037351114997281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082F04LogY ^ 2) = (q11EdgeS005G026082F04LogY * q11EdgeS005G026082F04LogY) := pow_two q11EdgeS005G026082F04LogY
  have hBridge8 : (q11EdgeS005G026082F04LogY ^ 2) = N3.frac (121772956074234908540449) (3422734715037351114997281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082F04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G026082F04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G026082F04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G026082F04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3422734715037351114997281 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (121772956074234908540449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3422734715037351114997281 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G026082F04LogY ^ 2) * q11EdgeS005G026082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G026082F04LogY ^ 2) * q11EdgeS005G026082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G026082F04LogY ^ 2) * q11EdgeS005G026082F04LogH6)) = q11EdgeS005G026082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G026082F04LogY ^ 2) 5 0 q11EdgeS005G026082F04LogH6 q11EdgeS005G026082F04LogH5 q11EdgeS005G026082F04LogH6_exact hBridge32
theorem q11EdgeS005G026082F04LogH4_exact : hsum (q11EdgeS005G026082F04LogY ^ 2) 4 2 = q11EdgeS005G026082F04LogH4 := by
  have hBridge1 : q11EdgeS005G026082F04LogY = N3.frac (-348959820143) (1850063435409) := by simp only [q11EdgeS005G026082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1850063435409 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1850063435409 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3422734715037351114997281 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-348959820143 : Int) * (-348959820143 : Int) * (3422734715037351114997281 : Int) = (121772956074234908540449 : Int) * 1850063435409 * 1850063435409 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082F04LogY * q11EdgeS005G026082F04LogY) = N3.frac (121772956074234908540449) (3422734715037351114997281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082F04LogY ^ 2) = (q11EdgeS005G026082F04LogY * q11EdgeS005G026082F04LogY) := pow_two q11EdgeS005G026082F04LogY
  have hBridge8 : (q11EdgeS005G026082F04LogY ^ 2) = N3.frac (121772956074234908540449) (3422734715037351114997281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082F04LogH4 = N3.frac (130458041986797900477556) (1140911571679117038332427) := by simp only [q11EdgeS005G026082F04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G026082F04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G026082F04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3422734715037351114997281 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3422734715037351114997281 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (121772956074234908540449 : Int) * (1 : Int) * (3422734715037351114997281 : Int) = (11070268734021355321859 : Int) * 3422734715037351114997281 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G026082F04LogY ^ 2) * q11EdgeS005G026082F04LogH5) = N3.frac (11070268734021355321859) (3422734715037351114997281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3422734715037351114997281 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1140911571679117038332427 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3422734715037351114997281 + (11070268734021355321859 : Int) * 9) * (1140911571679117038332427 : Int) = (130458041986797900477556 : Int) * 9 * 3422734715037351114997281 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G026082F04LogY ^ 2) * q11EdgeS005G026082F04LogH5)) = N3.frac (130458041986797900477556) (1140911571679117038332427) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1140911571679117038332427 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1140911571679117038332427 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (130458041986797900477556 : Int) * 1140911571679117038332427 = (130458041986797900477556 : Int) * 1140911571679117038332427 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G026082F04LogY ^ 2) * q11EdgeS005G026082F04LogH5)) = q11EdgeS005G026082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G026082F04LogY ^ 2) 4 1 q11EdgeS005G026082F04LogH5 q11EdgeS005G026082F04LogH4 q11EdgeS005G026082F04LogH5_exact hBridge32
theorem q11EdgeS005G026082F04LogH3_exact : hsum (q11EdgeS005G026082F04LogY ^ 2) 3 3 = q11EdgeS005G026082F04LogH3 := by
  have hBridge1 : q11EdgeS005G026082F04LogY = N3.frac (-348959820143) (1850063435409) := by simp only [q11EdgeS005G026082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1850063435409 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1850063435409 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3422734715037351114997281 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-348959820143 : Int) * (-348959820143 : Int) * (3422734715037351114997281 : Int) = (121772956074234908540449 : Int) * 1850063435409 * 1850063435409 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082F04LogY * q11EdgeS005G026082F04LogY) = N3.frac (121772956074234908540449) (3422734715037351114997281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082F04LogY ^ 2) = (q11EdgeS005G026082F04LogY * q11EdgeS005G026082F04LogY) := pow_two q11EdgeS005G026082F04LogY
  have hBridge8 : (q11EdgeS005G026082F04LogY ^ 2) = N3.frac (121772956074234908540449) (3422734715037351114997281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082F04LogH3 = N3.frac (573748781869808897982987361771106802794168252785) (3905037643173939046963898908137123369878879130987) := by simp only [q11EdgeS005G026082F04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G026082F04LogH4 = N3.frac (130458041986797900477556) (1140911571679117038332427) := by simp only [q11EdgeS005G026082F04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3422734715037351114997281 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1140911571679117038332427 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3905037643173939046963898908137123369878879130987 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (121772956074234908540449 : Int) * (130458041986797900477556 : Int) * (3905037643173939046963898908137123369878879130987 : Int) = (15886261416389034131001803465803464240042662644 : Int) * 3422734715037351114997281 * 1140911571679117038332427 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G026082F04LogY ^ 2) * q11EdgeS005G026082F04LogH4) = N3.frac (15886261416389034131001803465803464240042662644) (3905037643173939046963898908137123369878879130987) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3905037643173939046963898908137123369878879130987 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3905037643173939046963898908137123369878879130987 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3905037643173939046963898908137123369878879130987 + (15886261416389034131001803465803464240042662644 : Int) * 7) * (3905037643173939046963898908137123369878879130987 : Int) = (573748781869808897982987361771106802794168252785 : Int) * 7 * 3905037643173939046963898908137123369878879130987 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G026082F04LogY ^ 2) * q11EdgeS005G026082F04LogH4)) = N3.frac (573748781869808897982987361771106802794168252785) (3905037643173939046963898908137123369878879130987) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3905037643173939046963898908137123369878879130987 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3905037643173939046963898908137123369878879130987 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (573748781869808897982987361771106802794168252785 : Int) * 3905037643173939046963898908137123369878879130987 = (573748781869808897982987361771106802794168252785 : Int) * 3905037643173939046963898908137123369878879130987 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G026082F04LogY ^ 2) * q11EdgeS005G026082F04LogH4)) = q11EdgeS005G026082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G026082F04LogY ^ 2) 3 2 q11EdgeS005G026082F04LogH4 q11EdgeS005G026082F04LogH3 q11EdgeS005G026082F04LogH4_exact hBridge32
theorem q11EdgeS005G026082F04LogH2_exact : hsum (q11EdgeS005G026082F04LogY ^ 2) 2 4 = q11EdgeS005G026082F04LogH2 := by
  have hBridge1 : q11EdgeS005G026082F04LogY = N3.frac (-348959820143) (1850063435409) := by simp only [q11EdgeS005G026082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1850063435409 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1850063435409 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3422734715037351114997281 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-348959820143 : Int) * (-348959820143 : Int) * (3422734715037351114997281 : Int) = (121772956074234908540449 : Int) * 1850063435409 * 1850063435409 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082F04LogY * q11EdgeS005G026082F04LogY) = N3.frac (121772956074234908540449) (3422734715037351114997281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082F04LogY ^ 2) = (q11EdgeS005G026082F04LogY * q11EdgeS005G026082F04LogY) := pow_two q11EdgeS005G026082F04LogY
  have hBridge8 : (q11EdgeS005G026082F04LogY ^ 2) = N3.frac (121772956074234908540449) (3422734715037351114997281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082F04LogH2 = N3.frac (13715243330880471594465203588053946548220750711286629856281498112294848672) (66829539524095407347081265548129385935098671182722729128774474140739231735) := by simp only [q11EdgeS005G026082F04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G026082F04LogH3 = N3.frac (573748781869808897982987361771106802794168252785) (3905037643173939046963898908137123369878879130987) := by simp only [q11EdgeS005G026082F04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3422734715037351114997281 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3905037643173939046963898908137123369878879130987 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (13365907904819081469416253109625877187019734236544545825754894828147846347 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (121772956074234908540449 : Int) * (573748781869808897982987361771106802794168252785 : Int) * (13365907904819081469416253109625877187019734236544545825754894828147846347 : Int) = (69867085212278025009790095685613872240203294948416806105320656829400465 : Int) * 3422734715037351114997281 * 3905037643173939046963898908137123369878879130987 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G026082F04LogY ^ 2) * q11EdgeS005G026082F04LogH3) = N3.frac (69867085212278025009790095685613872240203294948416806105320656829400465) (13365907904819081469416253109625877187019734236544545825754894828147846347) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (13365907904819081469416253109625877187019734236544545825754894828147846347 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (66829539524095407347081265548129385935098671182722729128774474140739231735 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 13365907904819081469416253109625877187019734236544545825754894828147846347 + (69867085212278025009790095685613872240203294948416806105320656829400465 : Int) * 5) * (66829539524095407347081265548129385935098671182722729128774474140739231735 : Int) = (13715243330880471594465203588053946548220750711286629856281498112294848672 : Int) * 5 * 13365907904819081469416253109625877187019734236544545825754894828147846347 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G026082F04LogY ^ 2) * q11EdgeS005G026082F04LogH3)) = N3.frac (13715243330880471594465203588053946548220750711286629856281498112294848672) (66829539524095407347081265548129385935098671182722729128774474140739231735) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (66829539524095407347081265548129385935098671182722729128774474140739231735 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (66829539524095407347081265548129385935098671182722729128774474140739231735 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (13715243330880471594465203588053946548220750711286629856281498112294848672 : Int) * 66829539524095407347081265548129385935098671182722729128774474140739231735 = (13715243330880471594465203588053946548220750711286629856281498112294848672 : Int) * 66829539524095407347081265548129385935098671182722729128774474140739231735 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G026082F04LogY ^ 2) * q11EdgeS005G026082F04LogH3)) = q11EdgeS005G026082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G026082F04LogY ^ 2) 2 3 q11EdgeS005G026082F04LogH3 q11EdgeS005G026082F04LogH2 q11EdgeS005G026082F04LogH3_exact hBridge32
theorem q11EdgeS005G026082F04LogH1_exact : hsum (q11EdgeS005G026082F04LogY ^ 2) 1 5 = q11EdgeS005G026082F04LogH1 := by
  have hBridge1 : q11EdgeS005G026082F04LogY = N3.frac (-348959820143) (1850063435409) := by simp only [q11EdgeS005G026082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1850063435409 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1850063435409 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3422734715037351114997281 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-348959820143 : Int) * (-348959820143 : Int) * (3422734715037351114997281 : Int) = (121772956074234908540449 : Int) * 1850063435409 * 1850063435409 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082F04LogY * q11EdgeS005G026082F04LogY) = N3.frac (121772956074234908540449) (3422734715037351114997281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082F04LogY ^ 2) = (q11EdgeS005G026082F04LogY * q11EdgeS005G026082F04LogY) := pow_two q11EdgeS005G026082F04LogY
  have hBridge8 : (q11EdgeS005G026082F04LogY ^ 2) = N3.frac (121772956074234908540449) (3422734715037351114997281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082F04LogH1 = N3.frac (77916740696706113447976950934316097849944404648120421968971116366496103824697415551783802363904573) (228739784919082087514900924830542614402951963575391082411933627429234846314008319959356964553912535) := by simp only [q11EdgeS005G026082F04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G026082F04LogH2 = N3.frac (13715243330880471594465203588053946548220750711286629856281498112294848672) (66829539524095407347081265548129385935098671182722729128774474140739231735) := by simp only [q11EdgeS005G026082F04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3422734715037351114997281 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (66829539524095407347081265548129385935098671182722729128774474140739231735 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (228739784919082087514900924830542614402951963575391082411933627429234846314008319959356964553912535 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (121772956074234908540449 : Int) * (13715243330880471594465203588053946548220750711286629856281498112294848672 : Int) * (228739784919082087514900924830542614402951963575391082411933627429234846314008319959356964553912535 : Int) = (1670145723678750943009975990801893048960416789656727831659907223417821720027975565331480845933728 : Int) * 3422734715037351114997281 * 66829539524095407347081265548129385935098671182722729128774474140739231735 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G026082F04LogY ^ 2) * q11EdgeS005G026082F04LogH2) = N3.frac (1670145723678750943009975990801893048960416789656727831659907223417821720027975565331480845933728) (228739784919082087514900924830542614402951963575391082411933627429234846314008319959356964553912535) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (228739784919082087514900924830542614402951963575391082411933627429234846314008319959356964553912535 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (228739784919082087514900924830542614402951963575391082411933627429234846314008319959356964553912535 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 228739784919082087514900924830542614402951963575391082411933627429234846314008319959356964553912535 + (1670145723678750943009975990801893048960416789656727831659907223417821720027975565331480845933728 : Int) * 3) * (228739784919082087514900924830542614402951963575391082411933627429234846314008319959356964553912535 : Int) = (77916740696706113447976950934316097849944404648120421968971116366496103824697415551783802363904573 : Int) * 3 * 228739784919082087514900924830542614402951963575391082411933627429234846314008319959356964553912535 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G026082F04LogY ^ 2) * q11EdgeS005G026082F04LogH2)) = N3.frac (77916740696706113447976950934316097849944404648120421968971116366496103824697415551783802363904573) (228739784919082087514900924830542614402951963575391082411933627429234846314008319959356964553912535) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (228739784919082087514900924830542614402951963575391082411933627429234846314008319959356964553912535 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (228739784919082087514900924830542614402951963575391082411933627429234846314008319959356964553912535 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (77916740696706113447976950934316097849944404648120421968971116366496103824697415551783802363904573 : Int) * 228739784919082087514900924830542614402951963575391082411933627429234846314008319959356964553912535 = (77916740696706113447976950934316097849944404648120421968971116366496103824697415551783802363904573 : Int) * 228739784919082087514900924830542614402951963575391082411933627429234846314008319959356964553912535 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G026082F04LogY ^ 2) * q11EdgeS005G026082F04LogH2)) = q11EdgeS005G026082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G026082F04LogY ^ 2) 1 4 q11EdgeS005G026082F04LogH2 q11EdgeS005G026082F04LogH1 q11EdgeS005G026082F04LogH2_exact hBridge32
theorem q11EdgeS005G026082F04LogH0_exact : hsum (q11EdgeS005G026082F04LogY ^ 2) 0 6 = q11EdgeS005G026082F04LogH0 := by
  have hBridge1 : q11EdgeS005G026082F04LogY = N3.frac (-348959820143) (1850063435409) := by simp only [q11EdgeS005G026082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1850063435409 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1850063435409 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3422734715037351114997281 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-348959820143 : Int) * (-348959820143 : Int) * (3422734715037351114997281 : Int) = (121772956074234908540449 : Int) * 1850063435409 * 1850063435409 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082F04LogY * q11EdgeS005G026082F04LogY) = N3.frac (121772956074234908540449) (3422734715037351114997281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082F04LogY ^ 2) = (q11EdgeS005G026082F04LogY * q11EdgeS005G026082F04LogY) := pow_two q11EdgeS005G026082F04LogY
  have hBridge8 : (q11EdgeS005G026082F04LogY ^ 2) = N3.frac (121772956074234908540449) (3422734715037351114997281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082F04LogH0 = N3.frac (792403754395026957900106796835898730183989760607229232313371322542127429840093438613662631252382652203335574909308583390612) (782915602552719412882885432473117843064841621295257647235169773978099436304044525097420232978331871305287144208104436817335) := by simp only [q11EdgeS005G026082F04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G026082F04LogH1 = N3.frac (77916740696706113447976950934316097849944404648120421968971116366496103824697415551783802363904573) (228739784919082087514900924830542614402951963575391082411933627429234846314008319959356964553912535) := by simp only [q11EdgeS005G026082F04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3422734715037351114997281 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (228739784919082087514900924830542614402951963575391082411933627429234846314008319959356964553912535 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (782915602552719412882885432473117843064841621295257647235169773978099436304044525097420232978331871305287144208104436817335 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (121772956074234908540449 : Int) * (77916740696706113447976950934316097849944404648120421968971116366496103824697415551783802363904573 : Int) * (782915602552719412882885432473117843064841621295257647235169773978099436304044525097420232978331871305287144208104436817335 : Int) = (9488151842307545017221364362780887119148139311971585078201548564027993536048913516242398274050780898048430701204146573277 : Int) * 3422734715037351114997281 * 228739784919082087514900924830542614402951963575391082411933627429234846314008319959356964553912535 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G026082F04LogY ^ 2) * q11EdgeS005G026082F04LogH1) = N3.frac (9488151842307545017221364362780887119148139311971585078201548564027993536048913516242398274050780898048430701204146573277) (782915602552719412882885432473117843064841621295257647235169773978099436304044525097420232978331871305287144208104436817335) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (782915602552719412882885432473117843064841621295257647235169773978099436304044525097420232978331871305287144208104436817335 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (782915602552719412882885432473117843064841621295257647235169773978099436304044525097420232978331871305287144208104436817335 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 782915602552719412882885432473117843064841621295257647235169773978099436304044525097420232978331871305287144208104436817335 + (9488151842307545017221364362780887119148139311971585078201548564027993536048913516242398274050780898048430701204146573277 : Int) * 1) * (782915602552719412882885432473117843064841621295257647235169773978099436304044525097420232978331871305287144208104436817335 : Int) = (792403754395026957900106796835898730183989760607229232313371322542127429840093438613662631252382652203335574909308583390612 : Int) * 1 * 782915602552719412882885432473117843064841621295257647235169773978099436304044525097420232978331871305287144208104436817335 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G026082F04LogY ^ 2) * q11EdgeS005G026082F04LogH1)) = N3.frac (792403754395026957900106796835898730183989760607229232313371322542127429840093438613662631252382652203335574909308583390612) (782915602552719412882885432473117843064841621295257647235169773978099436304044525097420232978331871305287144208104436817335) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (782915602552719412882885432473117843064841621295257647235169773978099436304044525097420232978331871305287144208104436817335 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (782915602552719412882885432473117843064841621295257647235169773978099436304044525097420232978331871305287144208104436817335 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (792403754395026957900106796835898730183989760607229232313371322542127429840093438613662631252382652203335574909308583390612 : Int) * 782915602552719412882885432473117843064841621295257647235169773978099436304044525097420232978331871305287144208104436817335 = (792403754395026957900106796835898730183989760607229232313371322542127429840093438613662631252382652203335574909308583390612 : Int) * 782915602552719412882885432473117843064841621295257647235169773978099436304044525097420232978331871305287144208104436817335 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G026082F04LogY ^ 2) * q11EdgeS005G026082F04LogH1)) = q11EdgeS005G026082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G026082F04LogY ^ 2) 0 5 q11EdgeS005G026082F04LogH1 q11EdgeS005G026082F04LogH0 q11EdgeS005G026082F04LogH1_exact hBridge32
theorem q11EdgeS005G026082F04LogP0_exact : (q11EdgeS005G026082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G026082F04LogP0 := by
  have hBridge1 : q11EdgeS005G026082F04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G026082F04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G026082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G026082F04LogP1_exact : (q11EdgeS005G026082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G026082F04LogP1 := by
  have hBridge1 : q11EdgeS005G026082F04LogP1 = N3.frac (121772956074234908540449) (3422734715037351114997281) := by simp only [q11EdgeS005G026082F04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082F04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G026082F04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082F04LogY = N3.frac (-348959820143) (1850063435409) := by simp only [q11EdgeS005G026082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1850063435409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1850063435409 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3422734715037351114997281 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-348959820143 : Int) * (-348959820143 : Int) * (3422734715037351114997281 : Int) = (121772956074234908540449 : Int) * 1850063435409 * 1850063435409 := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082F04LogY * q11EdgeS005G026082F04LogY) = N3.frac (121772956074234908540449) (3422734715037351114997281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082F04LogY ^ 2) = (q11EdgeS005G026082F04LogY * q11EdgeS005G026082F04LogY) := pow_two q11EdgeS005G026082F04LogY
  have hBridge10 : (q11EdgeS005G026082F04LogY ^ 2) = N3.frac (121772956074234908540449) (3422734715037351114997281) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3422734715037351114997281 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3422734715037351114997281 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (121772956074234908540449 : Int) * (3422734715037351114997281 : Int) = (121772956074234908540449 : Int) * 1 * 3422734715037351114997281 := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082F04LogP0 * (q11EdgeS005G026082F04LogY ^ 2)) = N3.frac (121772956074234908540449) (3422734715037351114997281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3422734715037351114997281 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3422734715037351114997281 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (121772956074234908540449 : Int) * 3422734715037351114997281 = (121772956074234908540449 : Int) * 3422734715037351114997281 := by decide +kernel
  have hBridge19 : (q11EdgeS005G026082F04LogP0 * (q11EdgeS005G026082F04LogY ^ 2)) = q11EdgeS005G026082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082F04LogY ^ 2) 0 q11EdgeS005G026082F04LogP0 q11EdgeS005G026082F04LogP1 q11EdgeS005G026082F04LogP0_exact hBridge19
theorem q11EdgeS005G026082F04LogP2_exact : (q11EdgeS005G026082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G026082F04LogP2 := by
  have hBridge1 : q11EdgeS005G026082F04LogP2 = N3.frac (14828652831057544508231062240496827879469121601) (11715112929521817140891696724411370109636637392961) := by simp only [q11EdgeS005G026082F04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082F04LogP1 = N3.frac (121772956074234908540449) (3422734715037351114997281) := by simp only [q11EdgeS005G026082F04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082F04LogY = N3.frac (-348959820143) (1850063435409) := by simp only [q11EdgeS005G026082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1850063435409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1850063435409 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3422734715037351114997281 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-348959820143 : Int) * (-348959820143 : Int) * (3422734715037351114997281 : Int) = (121772956074234908540449 : Int) * 1850063435409 * 1850063435409 := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082F04LogY * q11EdgeS005G026082F04LogY) = N3.frac (121772956074234908540449) (3422734715037351114997281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082F04LogY ^ 2) = (q11EdgeS005G026082F04LogY * q11EdgeS005G026082F04LogY) := pow_two q11EdgeS005G026082F04LogY
  have hBridge10 : (q11EdgeS005G026082F04LogY ^ 2) = N3.frac (121772956074234908540449) (3422734715037351114997281) := hBridge9.trans hBridge8
  have hInt11 : (3422734715037351114997281 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3422734715037351114997281 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (11715112929521817140891696724411370109636637392961 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (121772956074234908540449 : Int) * (121772956074234908540449 : Int) * (11715112929521817140891696724411370109636637392961 : Int) = (14828652831057544508231062240496827879469121601 : Int) * 3422734715037351114997281 * 3422734715037351114997281 := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082F04LogP1 * (q11EdgeS005G026082F04LogY ^ 2)) = N3.frac (14828652831057544508231062240496827879469121601) (11715112929521817140891696724411370109636637392961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11715112929521817140891696724411370109636637392961 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (11715112929521817140891696724411370109636637392961 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (14828652831057544508231062240496827879469121601 : Int) * 11715112929521817140891696724411370109636637392961 = (14828652831057544508231062240496827879469121601 : Int) * 11715112929521817140891696724411370109636637392961 := by decide +kernel
  have hBridge19 : (q11EdgeS005G026082F04LogP1 * (q11EdgeS005G026082F04LogY ^ 2)) = q11EdgeS005G026082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082F04LogY ^ 2) 1 q11EdgeS005G026082F04LogP1 q11EdgeS005G026082F04LogP2 q11EdgeS005G026082F04LogP1_exact hBridge19
theorem q11EdgeS005G026082F04LogP3_exact : (q11EdgeS005G026082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G026082F04LogP3 := by
  have hBridge1 : q11EdgeS005G026082F04LogP3 = N3.frac (1805728889836449487560489733211938659600691896815718017522255008138849) (40097723714457244408248759328877631561059202709633637477264684484443539041) := by simp only [q11EdgeS005G026082F04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082F04LogP2 = N3.frac (14828652831057544508231062240496827879469121601) (11715112929521817140891696724411370109636637392961) := by simp only [q11EdgeS005G026082F04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082F04LogY = N3.frac (-348959820143) (1850063435409) := by simp only [q11EdgeS005G026082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1850063435409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1850063435409 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3422734715037351114997281 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-348959820143 : Int) * (-348959820143 : Int) * (3422734715037351114997281 : Int) = (121772956074234908540449 : Int) * 1850063435409 * 1850063435409 := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082F04LogY * q11EdgeS005G026082F04LogY) = N3.frac (121772956074234908540449) (3422734715037351114997281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082F04LogY ^ 2) = (q11EdgeS005G026082F04LogY * q11EdgeS005G026082F04LogY) := pow_two q11EdgeS005G026082F04LogY
  have hBridge10 : (q11EdgeS005G026082F04LogY ^ 2) = N3.frac (121772956074234908540449) (3422734715037351114997281) := hBridge9.trans hBridge8
  have hInt11 : (11715112929521817140891696724411370109636637392961 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3422734715037351114997281 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (40097723714457244408248759328877631561059202709633637477264684484443539041 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (14828652831057544508231062240496827879469121601 : Int) * (121772956074234908540449 : Int) * (40097723714457244408248759328877631561059202709633637477264684484443539041 : Int) = (1805728889836449487560489733211938659600691896815718017522255008138849 : Int) * 11715112929521817140891696724411370109636637392961 * 3422734715037351114997281 := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082F04LogP2 * (q11EdgeS005G026082F04LogY ^ 2)) = N3.frac (1805728889836449487560489733211938659600691896815718017522255008138849) (40097723714457244408248759328877631561059202709633637477264684484443539041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40097723714457244408248759328877631561059202709633637477264684484443539041 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (40097723714457244408248759328877631561059202709633637477264684484443539041 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1805728889836449487560489733211938659600691896815718017522255008138849 : Int) * 40097723714457244408248759328877631561059202709633637477264684484443539041 = (1805728889836449487560489733211938659600691896815718017522255008138849 : Int) * 40097723714457244408248759328877631561059202709633637477264684484443539041 := by decide +kernel
  have hBridge19 : (q11EdgeS005G026082F04LogP2 * (q11EdgeS005G026082F04LogY ^ 2)) = q11EdgeS005G026082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082F04LogY ^ 2) 2 q11EdgeS005G026082F04LogP2 q11EdgeS005G026082F04LogP3 q11EdgeS005G026082F04LogP2_exact hBridge19
theorem q11EdgeS005G026082F04LogP4_exact : (q11EdgeS005G026082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G026082F04LogP4 := by
  have hBridge1 : q11EdgeS005G026082F04LogP4 = N3.frac (219888944784030929630781399159788533952765958642256686595139443053736676501255903634524803201) (137243870951449252508940554898325568641771178145234649447160176457540907788404991975614178732347521) := by simp only [q11EdgeS005G026082F04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082F04LogP3 = N3.frac (1805728889836449487560489733211938659600691896815718017522255008138849) (40097723714457244408248759328877631561059202709633637477264684484443539041) := by simp only [q11EdgeS005G026082F04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082F04LogY = N3.frac (-348959820143) (1850063435409) := by simp only [q11EdgeS005G026082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1850063435409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1850063435409 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3422734715037351114997281 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-348959820143 : Int) * (-348959820143 : Int) * (3422734715037351114997281 : Int) = (121772956074234908540449 : Int) * 1850063435409 * 1850063435409 := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082F04LogY * q11EdgeS005G026082F04LogY) = N3.frac (121772956074234908540449) (3422734715037351114997281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082F04LogY ^ 2) = (q11EdgeS005G026082F04LogY * q11EdgeS005G026082F04LogY) := pow_two q11EdgeS005G026082F04LogY
  have hBridge10 : (q11EdgeS005G026082F04LogY ^ 2) = N3.frac (121772956074234908540449) (3422734715037351114997281) := hBridge9.trans hBridge8
  have hInt11 : (40097723714457244408248759328877631561059202709633637477264684484443539041 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3422734715037351114997281 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (137243870951449252508940554898325568641771178145234649447160176457540907788404991975614178732347521 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1805728889836449487560489733211938659600691896815718017522255008138849 : Int) * (121772956074234908540449 : Int) * (137243870951449252508940554898325568641771178145234649447160176457540907788404991975614178732347521 : Int) = (219888944784030929630781399159788533952765958642256686595139443053736676501255903634524803201 : Int) * 40097723714457244408248759328877631561059202709633637477264684484443539041 * 3422734715037351114997281 := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082F04LogP3 * (q11EdgeS005G026082F04LogY ^ 2)) = N3.frac (219888944784030929630781399159788533952765958642256686595139443053736676501255903634524803201) (137243870951449252508940554898325568641771178145234649447160176457540907788404991975614178732347521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (137243870951449252508940554898325568641771178145234649447160176457540907788404991975614178732347521 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (137243870951449252508940554898325568641771178145234649447160176457540907788404991975614178732347521 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (219888944784030929630781399159788533952765958642256686595139443053736676501255903634524803201 : Int) * 137243870951449252508940554898325568641771178145234649447160176457540907788404991975614178732347521 = (219888944784030929630781399159788533952765958642256686595139443053736676501255903634524803201 : Int) * 137243870951449252508940554898325568641771178145234649447160176457540907788404991975614178732347521 := by decide +kernel
  have hBridge19 : (q11EdgeS005G026082F04LogP3 * (q11EdgeS005G026082F04LogY ^ 2)) = q11EdgeS005G026082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082F04LogY ^ 2) 3 q11EdgeS005G026082F04LogP3 q11EdgeS005G026082F04LogP4 q11EdgeS005G026082F04LogP3_exact hBridge19
theorem q11EdgeS005G026082F04LogP5_exact : (q11EdgeS005G026082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G026082F04LogP5 := by
  have hBridge1 : q11EdgeS005G026082F04LogP5 = N3.frac (26776526814395663601666615815383629137099030671988353909033844836871175759095567193272655910297098408719635873177249) (469749361531631647729731259483870705838904972777154588341101864386859661782426715058452139786999122783172286524862662090401) := by simp only [q11EdgeS005G026082F04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082F04LogP4 = N3.frac (219888944784030929630781399159788533952765958642256686595139443053736676501255903634524803201) (137243870951449252508940554898325568641771178145234649447160176457540907788404991975614178732347521) := by simp only [q11EdgeS005G026082F04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082F04LogY = N3.frac (-348959820143) (1850063435409) := by simp only [q11EdgeS005G026082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1850063435409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1850063435409 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3422734715037351114997281 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-348959820143 : Int) * (-348959820143 : Int) * (3422734715037351114997281 : Int) = (121772956074234908540449 : Int) * 1850063435409 * 1850063435409 := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082F04LogY * q11EdgeS005G026082F04LogY) = N3.frac (121772956074234908540449) (3422734715037351114997281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082F04LogY ^ 2) = (q11EdgeS005G026082F04LogY * q11EdgeS005G026082F04LogY) := pow_two q11EdgeS005G026082F04LogY
  have hBridge10 : (q11EdgeS005G026082F04LogY ^ 2) = N3.frac (121772956074234908540449) (3422734715037351114997281) := hBridge9.trans hBridge8
  have hInt11 : (137243870951449252508940554898325568641771178145234649447160176457540907788404991975614178732347521 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3422734715037351114997281 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (469749361531631647729731259483870705838904972777154588341101864386859661782426715058452139786999122783172286524862662090401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (219888944784030929630781399159788533952765958642256686595139443053736676501255903634524803201 : Int) * (121772956074234908540449 : Int) * (469749361531631647729731259483870705838904972777154588341101864386859661782426715058452139786999122783172286524862662090401 : Int) = (26776526814395663601666615815383629137099030671988353909033844836871175759095567193272655910297098408719635873177249 : Int) * 137243870951449252508940554898325568641771178145234649447160176457540907788404991975614178732347521 * 3422734715037351114997281 := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082F04LogP4 * (q11EdgeS005G026082F04LogY ^ 2)) = N3.frac (26776526814395663601666615815383629137099030671988353909033844836871175759095567193272655910297098408719635873177249) (469749361531631647729731259483870705838904972777154588341101864386859661782426715058452139786999122783172286524862662090401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (469749361531631647729731259483870705838904972777154588341101864386859661782426715058452139786999122783172286524862662090401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (469749361531631647729731259483870705838904972777154588341101864386859661782426715058452139786999122783172286524862662090401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (26776526814395663601666615815383629137099030671988353909033844836871175759095567193272655910297098408719635873177249 : Int) * 469749361531631647729731259483870705838904972777154588341101864386859661782426715058452139786999122783172286524862662090401 = (26776526814395663601666615815383629137099030671988353909033844836871175759095567193272655910297098408719635873177249 : Int) * 469749361531631647729731259483870705838904972777154588341101864386859661782426715058452139786999122783172286524862662090401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G026082F04LogP4 * (q11EdgeS005G026082F04LogY ^ 2)) = q11EdgeS005G026082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082F04LogY ^ 2) 4 q11EdgeS005G026082F04LogP4 q11EdgeS005G026082F04LogP5 q11EdgeS005G026082F04LogP4_exact hBridge19
theorem q11EdgeS005G026082F04LogP6_exact : (q11EdgeS005G026082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G026082F04LogP6 := by
  have hBridge1 : q11EdgeS005G026082F04LogP6 = N3.frac (3260656823589976329454092637737606663615747774169621165417474046985142585515450252191914285795602535906261202622839827410975235230863044801) (1607827447080946873699669420754105422188273003994880435099719000369051825853599238320806046807828662581447551286466681668085621174598606568891199681) := by simp only [q11EdgeS005G026082F04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082F04LogP5 = N3.frac (26776526814395663601666615815383629137099030671988353909033844836871175759095567193272655910297098408719635873177249) (469749361531631647729731259483870705838904972777154588341101864386859661782426715058452139786999122783172286524862662090401) := by simp only [q11EdgeS005G026082F04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082F04LogY = N3.frac (-348959820143) (1850063435409) := by simp only [q11EdgeS005G026082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1850063435409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1850063435409 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3422734715037351114997281 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-348959820143 : Int) * (-348959820143 : Int) * (3422734715037351114997281 : Int) = (121772956074234908540449 : Int) * 1850063435409 * 1850063435409 := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082F04LogY * q11EdgeS005G026082F04LogY) = N3.frac (121772956074234908540449) (3422734715037351114997281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082F04LogY ^ 2) = (q11EdgeS005G026082F04LogY * q11EdgeS005G026082F04LogY) := pow_two q11EdgeS005G026082F04LogY
  have hBridge10 : (q11EdgeS005G026082F04LogY ^ 2) = N3.frac (121772956074234908540449) (3422734715037351114997281) := hBridge9.trans hBridge8
  have hInt11 : (469749361531631647729731259483870705838904972777154588341101864386859661782426715058452139786999122783172286524862662090401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3422734715037351114997281 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1607827447080946873699669420754105422188273003994880435099719000369051825853599238320806046807828662581447551286466681668085621174598606568891199681 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (26776526814395663601666615815383629137099030671988353909033844836871175759095567193272655910297098408719635873177249 : Int) * (121772956074234908540449 : Int) * (1607827447080946873699669420754105422188273003994880435099719000369051825853599238320806046807828662581447551286466681668085621174598606568891199681 : Int) = (3260656823589976329454092637737606663615747774169621165417474046985142585515450252191914285795602535906261202622839827410975235230863044801 : Int) * 469749361531631647729731259483870705838904972777154588341101864386859661782426715058452139786999122783172286524862662090401 * 3422734715037351114997281 := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082F04LogP5 * (q11EdgeS005G026082F04LogY ^ 2)) = N3.frac (3260656823589976329454092637737606663615747774169621165417474046985142585515450252191914285795602535906261202622839827410975235230863044801) (1607827447080946873699669420754105422188273003994880435099719000369051825853599238320806046807828662581447551286466681668085621174598606568891199681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1607827447080946873699669420754105422188273003994880435099719000369051825853599238320806046807828662581447551286466681668085621174598606568891199681 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1607827447080946873699669420754105422188273003994880435099719000369051825853599238320806046807828662581447551286466681668085621174598606568891199681 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3260656823589976329454092637737606663615747774169621165417474046985142585515450252191914285795602535906261202622839827410975235230863044801 : Int) * 1607827447080946873699669420754105422188273003994880435099719000369051825853599238320806046807828662581447551286466681668085621174598606568891199681 = (3260656823589976329454092637737606663615747774169621165417474046985142585515450252191914285795602535906261202622839827410975235230863044801 : Int) * 1607827447080946873699669420754105422188273003994880435099719000369051825853599238320806046807828662581447551286466681668085621174598606568891199681 := by decide +kernel
  have hBridge19 : (q11EdgeS005G026082F04LogP5 * (q11EdgeS005G026082F04LogY ^ 2)) = q11EdgeS005G026082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082F04LogY ^ 2) 5 q11EdgeS005G026082F04LogP5 q11EdgeS005G026082F04LogP6 q11EdgeS005G026082F04LogP5_exact hBridge19
def q11EdgeS005G026082F04LogPositive : QI := ⟨((3390809413313 : Rat) / 1099511627776), ((847702353765 : Rat) / 274877906944)⟩
theorem q11EdgeS005G026082F04LogPositive_exact : logPos q11EdgeS005G026082F04LogArgument q11EdgeS005G026082F04LogK = q11EdgeS005G026082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G026082F04LogArgument q11EdgeS005G026082F04LogK q11EdgeS005G026082F04LogDown q11EdgeS005G026082F04LogUp q11EdgeS005G026082F04LogY q11EdgeS005G026082F04LogH0 q11EdgeS005G026082F04LogP6 q11EdgeS005G026082F04LogPositive
    q11EdgeS005G026082F04LogDown_exact q11EdgeS005G026082F04LogUp_exact q11EdgeS005G026082F04LogY_exact q11EdgeS005G026082F04LogH0_exact q11EdgeS005G026082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G026082F04LogDown = N3.frac (750551807633) (1099511627776) := by simp only [q11EdgeS005G026082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G026082F04LogUp = N3.frac (375275903817) (549755813888) := by simp only [q11EdgeS005G026082F04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G026082F04LogY = N3.frac (-348959820143) (1850063435409) := by simp only [q11EdgeS005G026082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G026082F04LogH0 = N3.frac (792403754395026957900106796835898730183989760607229232313371322542127429840093438613662631252382652203335574909308583390612) (782915602552719412882885432473117843064841621295257647235169773978099436304044525097420232978331871305287144208104436817335) := by simp only [q11EdgeS005G026082F04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G026082F04LogP6 = N3.frac (3260656823589976329454092637737606663615747774169621165417474046985142585515450252191914285795602535906261202622839827410975235230863044801) (1607827447080946873699669420754105422188273003994880435099719000369051825853599238320806046807828662581447551286466681668085621174598606568891199681) := by simp only [q11EdgeS005G026082F04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (750551807633 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G026082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1850063435409 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-348959820143 : Int) * 1 < (0 : Int) * 1850063435409 := by decide +kernel
  have hBridge16 : q11EdgeS005G026082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G026082F04LogY) = N3.frac (348959820143) (1850063435409) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-348959820143) (1850063435409))
  have hInt18 : (1850063435409 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (782915602552719412882885432473117843064841621295257647235169773978099436304044525097420232978331871305287144208104436817335 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1448443529293991327033356515781777083781837015437993735163676822573280695457266987943031196627237817685175203038848491198133972304015015 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-348959820143 : Int) * (792403754395026957900106796835898730183989760607229232313371322542127429840093438613662631252382652203335574909308583390612 : Int) * (1448443529293991327033356515781777083781837015437993735163676822573280695457266987943031196627237817685175203038848491198133972304015015 : Int) = (-276517071614326553002457700784347062370767152159652339373646020528274829457585857588938123064311581153089304885025826796474080634697516 : Int) * 1850063435409 * 782915602552719412882885432473117843064841621295257647235169773978099436304044525097420232978331871305287144208104436817335 := by decide +kernel
  have hBridge22 : (q11EdgeS005G026082F04LogY * q11EdgeS005G026082F04LogH0) = N3.frac (-276517071614326553002457700784347062370767152159652339373646020528274829457585857588938123064311581153089304885025826796474080634697516) (1448443529293991327033356515781777083781837015437993735163676822573280695457266987943031196627237817685175203038848491198133972304015015) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1448443529293991327033356515781777083781837015437993735163676822573280695457266987943031196627237817685175203038848491198133972304015015 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1448443529293991327033356515781777083781837015437993735163676822573280695457266987943031196627237817685175203038848491198133972304015015 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-276517071614326553002457700784347062370767152159652339373646020528274829457585857588938123064311581153089304885025826796474080634697516 : Int) * (1448443529293991327033356515781777083781837015437993735163676822573280695457266987943031196627237817685175203038848491198133972304015015 : Int) = (-553034143228653106004915401568694124741534304319304678747292041056549658915171715177876246128623162306178609770051653592948161269395032 : Int) * 1 * 1448443529293991327033356515781777083781837015437993735163676822573280695457266987943031196627237817685175203038848491198133972304015015 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G026082F04LogY * q11EdgeS005G026082F04LogH0)) = N3.frac (-553034143228653106004915401568694124741534304319304678747292041056549658915171715177876246128623162306178609770051653592948161269395032) (1448443529293991327033356515781777083781837015437993735163676822573280695457266987943031196627237817685175203038848491198133972304015015) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1850063435409 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1607827447080946873699669420754105422188273003994880435099719000369051825853599238320806046807828662581447551286466681668085621174598606568891199681 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2974582770291458722065428838267965360814190688163540878808786799313319359782673810735296155399271953531290747001191266576074886986633651875467247109778264904529 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (348959820143 : Int) * (3260656823589976329454092637737606663615747774169621165417474046985142585515450252191914285795602535906261202622839827410975235230863044801 : Int) * (2974582770291458722065428838267965360814190688163540878808786799313319359782673810735296155399271953531290747001191266576074886986633651875467247109778264904529 : Int) = (1137838218708003819503927480240175675762629645336683583058527794945305688034681516952554400690105760590163608774845066037231079430389085196422311226543 : Int) * 1850063435409 * 1607827447080946873699669420754105422188273003994880435099719000369051825853599238320806046807828662581447551286466681668085621174598606568891199681 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G026082F04LogY) * q11EdgeS005G026082F04LogP6) = N3.frac (1137838218708003819503927480240175675762629645336683583058527794945305688034681516952554400690105760590163608774845066037231079430389085196422311226543) (2974582770291458722065428838267965360814190688163540878808786799313319359782673810735296155399271953531290747001191266576074886986633651875467247109778264904529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1850063435409 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1850063435409 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3422734715037351114997281 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-348959820143 : Int) * (-348959820143 : Int) * (3422734715037351114997281 : Int) = (121772956074234908540449 : Int) * 1850063435409 * 1850063435409 := by decide +kernel
  have hBridge37 : (q11EdgeS005G026082F04LogY * q11EdgeS005G026082F04LogY) = N3.frac (121772956074234908540449) (3422734715037351114997281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G026082F04LogY ^ 2) = (q11EdgeS005G026082F04LogY * q11EdgeS005G026082F04LogY) := pow_two q11EdgeS005G026082F04LogY
  have hBridge39 : (q11EdgeS005G026082F04LogY ^ 2) = N3.frac (121772956074234908540449) (3422734715037351114997281) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3422734715037351114997281 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3422734715037351114997281 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3422734715037351114997281 - (121772956074234908540449 : Int) * 1) * (3422734715037351114997281 : Int) = (3300961758963116206456832 : Int) * 1 * 3422734715037351114997281 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G026082F04LogY ^ 2)) = N3.frac (3300961758963116206456832) (3422734715037351114997281) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2974582770291458722065428838267965360814190688163540878808786799313319359782673810735296155399271953531290747001191266576074886986633651875467247109778264904529 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3422734715037351114997281 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (2868754020130222528152813353303684301408619557382200436065663110330717695615973232592460667534818856132837323764442525115509538805439480393384597189652526399488 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3300961758963116206456832 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1137838218708003819503927480240175675762629645336683583058527794945305688034681516952554400690105760590163608774845066037231079430389085196422311226543 : Int) * 3422734715037351114997281 * (2868754020130222528152813353303684301408619557382200436065663110330717695615973232592460667534818856132837323764442525115509538805439480393384597189652526399488 : Int) = (1137838218708003819503927480240175675762629645336683583058527794945305688034681516952554400690105760590163608774845066037231079430389085196422311226543 : Int) * 2974582770291458722065428838267965360814190688163540878808786799313319359782673810735296155399271953531290747001191266576074886986633651875467247109778264904529 * (3300961758963116206456832 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G026082F04LogY) * q11EdgeS005G026082F04LogP6) / ((1 : Rat) - (q11EdgeS005G026082F04LogY ^ 2))) = N3.frac (1137838218708003819503927480240175675762629645336683583058527794945305688034681516952554400690105760590163608774845066037231079430389085196422311226543) (2868754020130222528152813353303684301408619557382200436065663110330717695615973232592460667534818856132837323764442525115509538805439480393384597189652526399488) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (2868754020130222528152813353303684301408619557382200436065663110330717695615973232592460667534818856132837323764442525115509538805439480393384597189652526399488 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (1434377010065111264076406676651842150704309778691100218032831555165358847807986616296230333767409428066418661882221262557754769402719740196692298594826263199744 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (1137838218708003819503927480240175675762629645336683583058527794945305688034681516952554400690105760590163608774845066037231079430389085196422311226543 : Int) * (1434377010065111264076406676651842150704309778691100218032831555165358847807986616296230333767409428066418661882221262557754769402719740196692298594826263199744 : Int) = (1137838218708003819503927480240175675762629645336683583058527794945305688034681516952554400690105760590163608774845066037231079430389085196422311226543 : Int) * 1 * 2868754020130222528152813353303684301408619557382200436065663110330717695615973232592460667534818856132837323764442525115509538805439480393384597189652526399488 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G026082F04LogY) * q11EdgeS005G026082F04LogP6) / ((1 : Rat) - (q11EdgeS005G026082F04LogY ^ 2)))) = N3.frac (1137838218708003819503927480240175675762629645336683583058527794945305688034681516952554400690105760590163608774845066037231079430389085196422311226543) (1434377010065111264076406676651842150704309778691100218032831555165358847807986616296230333767409428066418661882221262557754769402719740196692298594826263199744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS005G026082F04LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS005G026082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G026082F04LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G026082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((375275903817 : Int) * 1099511627776 - (750551807633 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G026082F04LogUp - q11EdgeS005G026082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (750551807633 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (750551807633 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (750551807633 : Int) = (1 : Int) * 1099511627776 * (750551807633 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G026082F04LogUp - q11EdgeS005G026082F04LogDown) / q11EdgeS005G026082F04LogDown) = N3.frac (1) (750551807633) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1448443529293991327033356515781777083781837015437993735163676822573280695457266987943031196627237817685175203038848491198133972304015015 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (1434377010065111264076406676651842150704309778691100218032831555165358847807986616296230333767409428066418661882221262557754769402719740196692298594826263199744 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (7171885050325556320382033383259210753521548893455501090164157775826794239039933081481151668837047140332093309411106312788773847013598700983461492974131315998720 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-553034143228653106004915401568694124741534304319304678747292041056549658915171715177876246128623162306178609770051653592948161269395032 : Int) * 1434377010065111264076406676651842150704309778691100218032831555165358847807986616296230333767409428066418661882221262557754769402719740196692298594826263199744 - (1137838218708003819503927480240175675762629645336683583058527794945305688034681516952554400690105760590163608774845066037231079430389085196422311226543 : Int) * 1448443529293991327033356515781777083781837015437993735163676822573280695457266987943031196627237817685175203038848491198133972304015015) * (7171885050325556320382033383259210753521548893455501090164157775826794239039933081481151668837047140332093309411106312788773847013598700983461492974131315998720 : Int) = (-2738316842987263141796464943922349166805874907805367061509521576766699491523711721848943996866789680844704753936856761390817399962598109468669182298274851020651 : Int) * 1448443529293991327033356515781777083781837015437993735163676822573280695457266987943031196627237817685175203038848491198133972304015015 * 1434377010065111264076406676651842150704309778691100218032831555165358847807986616296230333767409428066418661882221262557754769402719740196692298594826263199744 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G026082F04LogY * q11EdgeS005G026082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G026082F04LogY) * q11EdgeS005G026082F04LogP6) / ((1 : Rat) - (q11EdgeS005G026082F04LogY ^ 2))))) = N3.frac (-2738316842987263141796464943922349166805874907805367061509521576766699491523711721848943996866789680844704753936856761390817399962598109468669182298274851020651) (7171885050325556320382033383259210753521548893455501090164157775826794239039933081481151668837047140332093309411106312788773847013598700983461492974131315998720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G026082F04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (7171885050325556320382033383259210753521548893455501090164157775826794239039933081481151668837047140332093309411106312788773847013598700983461492974131315998720 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (136792851454268576057091396012481894560271242016897222331317096249137768536375676755545647980442946249620310009214521652007557811996435184163312777979494400000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-2738316842987263141796464943922349166805874907805367061509521576766699491523711721848943996866789680844704753936856761390817399962598109468669182298274851020651 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 7171885050325556320382033383259210753521548893455501090164157775826794239039933081481151668837047140332093309411106312788773847013598700983461492974131315998720) * (136792851454268576057091396012481894560271242016897222331317096249137768536375676755545647980442946249620310009214521652007557811996435184163312777979494400000000000000000000 : Int) = (421858647664616414132346174610756776419130689283901695380720320538408740809876823580359467827060023550012594954840989817151116380071610953777567869454152327840441028908984449 : Int) * 7171885050325556320382033383259210753521548893455501090164157775826794239039933081481151668837047140332093309411106312788773847013598700983461492974131315998720 * 200000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G026082F04LogY * q11EdgeS005G026082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G026082F04LogY) * q11EdgeS005G026082F04LogP6) / ((1 : Rat) - (q11EdgeS005G026082F04LogY ^ 2))))) + ((q11EdgeS005G026082F04LogK : Rat) * L2.lo)) = N3.frac (421858647664616414132346174610756776419130689283901695380720320538408740809876823580359467827060023550012594954840989817151116380071610953777567869454152327840441028908984449) (136792851454268576057091396012481894560271242016897222331317096249137768536375676755545647980442946249620310009214521652007557811996435184163312777979494400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1448443529293991327033356515781777083781837015437993735163676822573280695457266987943031196627237817685175203038848491198133972304015015 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1434377010065111264076406676651842150704309778691100218032831555165358847807986616296230333767409428066418661882221262557754769402719740196692298594826263199744 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (7171885050325556320382033383259210753521548893455501090164157775826794239039933081481151668837047140332093309411106312788773847013598700983461492974131315998720 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-553034143228653106004915401568694124741534304319304678747292041056549658915171715177876246128623162306178609770051653592948161269395032 : Int) * 1434377010065111264076406676651842150704309778691100218032831555165358847807986616296230333767409428066418661882221262557754769402719740196692298594826263199744 + (1137838218708003819503927480240175675762629645336683583058527794945305688034681516952554400690105760590163608774845066037231079430389085196422311226543 : Int) * 1448443529293991327033356515781777083781837015437993735163676822573280695457266987943031196627237817685175203038848491198133972304015015) * (7171885050325556320382033383259210753521548893455501090164157775826794239039933081481151668837047140332093309411106312788773847013598700983461492974131315998720 : Int) = (-2738316831608880954716426748883074364404118150179070608142685746181421542070654841502128827341245673943647148035220673642366739590287315164778330334051738755221 : Int) * 1448443529293991327033356515781777083781837015437993735163676822573280695457266987943031196627237817685175203038848491198133972304015015 * 1434377010065111264076406676651842150704309778691100218032831555165358847807986616296230333767409428066418661882221262557754769402719740196692298594826263199744 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G026082F04LogY * q11EdgeS005G026082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G026082F04LogY) * q11EdgeS005G026082F04LogP6) / ((1 : Rat) - (q11EdgeS005G026082F04LogY ^ 2))))) = N3.frac (-2738316831608880954716426748883074364404118150179070608142685746181421542070654841502128827341245673943647148035220673642366739590287315164778330334051738755221) (7171885050325556320382033383259210753521548893455501090164157775826794239039933081481151668837047140332093309411106312788773847013598700983461492974131315998720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (7171885050325556320382033383259210753521548893455501090164157775826794239039933081481151668837047140332093309411106312788773847013598700983461492974131315998720 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (750551807633 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (7171885050325556320382033383259210753521548893455501090164157775826794239039933081481151668837047140332093309411106312788773847013598700983461492974131315998720 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-2738316831608880954716426748883074364404118150179070608142685746181421542070654841502128827341245673943647148035220673642366739590287315164778330334051738755221 : Int) * 750551807633 + (1 : Int) * 7171885050325556320382033383259210753521548893455501090164157775826794239039933081481151668837047140332093309411106312788773847013598700983461492974131315998720) * (7171885050325556320382033383259210753521548893455501090164157775826794239039933081481151668837047140332093309411106312788773847013598700983461492974131315998720 : Int) = (-2738316831599325471700612844418819531349821204851548956461239197381348514752794333111088165613876849161892167791090516195584765952355903810248055632353768415381 : Int) * 7171885050325556320382033383259210753521548893455501090164157775826794239039933081481151668837047140332093309411106312788773847013598700983461492974131315998720 * 750551807633 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G026082F04LogY * q11EdgeS005G026082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G026082F04LogY) * q11EdgeS005G026082F04LogP6) / ((1 : Rat) - (q11EdgeS005G026082F04LogY ^ 2))))) + ((q11EdgeS005G026082F04LogUp - q11EdgeS005G026082F04LogDown) / q11EdgeS005G026082F04LogDown)) = N3.frac (-2738316831599325471700612844418819531349821204851548956461239197381348514752794333111088165613876849161892167791090516195584765952355903810248055632353768415381) (7171885050325556320382033383259210753521548893455501090164157775826794239039933081481151668837047140332093309411106312788773847013598700983461492974131315998720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G026082F04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (7171885050325556320382033383259210753521548893455501090164157775826794239039933081481151668837047140332093309411106312788773847013598700983461492974131315998720 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (136792851454268576057091396012481894560271242016897222331317096249137768536375676755545647980442946249620310009214521652007557811996435184163312777979494400000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-2738316831599325471700612844418819531349821204851548956461239197381348514752794333111088165613876849161892167791090516195584765952355903810248055632353768415381 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 7171885050325556320382033383259210753521548893455501090164157775826794239039933081481151668837047140332093309411106312788773847013598700983461492974131315998720) * (136792851454268576057091396012481894560271242016897222331317096249137768536375676755545647980442946249620310009214521652007557811996435184163312777979494400000000000000000000 : Int) = (421858647881824087589143040546180768901467951816519534408428185754714063117878116335810475716771641917974828393141150814482604046340870162883345531750239137193073693873100671 : Int) * 7171885050325556320382033383259210753521548893455501090164157775826794239039933081481151668837047140332093309411106312788773847013598700983461492974131315998720 * 100000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G026082F04LogY * q11EdgeS005G026082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G026082F04LogY) * q11EdgeS005G026082F04LogP6) / ((1 : Rat) - (q11EdgeS005G026082F04LogY ^ 2))))) + ((q11EdgeS005G026082F04LogUp - q11EdgeS005G026082F04LogDown) / q11EdgeS005G026082F04LogDown)) + ((q11EdgeS005G026082F04LogK : Rat) * L2.hi)) = N3.frac (421858647881824087589143040546180768901467951816519534408428185754714063117878116335810475716771641917974828393141150814482604046340870162883345531750239137193073693873100671) (136792851454268576057091396012481894560271242016897222331317096249137768536375676755545647980442946249620310009214521652007557811996435184163312777979494400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (136792851454268576057091396012481894560271242016897222331317096249137768536375676755545647980442946249620310009214521652007557811996435184163312777979494400000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (3390809413313 : Int) * 136792851454268576057091396012481894560271242016897222331317096249137768536375676755545647980442946249620310009214521652007557811996435184163312777979494400000000000000000000 ≤ (421858647664616414132346174610756776419130689283901695380720320538408740809876823580359467827060023550012594954840989817151116380071610953777567869454152327840441028908984449 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (421858647664616414132346174610756776419130689283901695380720320538408740809876823580359467827060023550012594954840989817151116380071610953777567869454152327840441028908984449 : Int) * 1099511627776 < ((3390809413313 : Int)+1) * 136792851454268576057091396012481894560271242016897222331317096249137768536375676755545647980442946249620310009214521652007557811996435184163312777979494400000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G026082F04LogY * q11EdgeS005G026082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G026082F04LogY) * q11EdgeS005G026082F04LogP6) / ((1 : Rat) - (q11EdgeS005G026082F04LogY ^ 2))))) + ((q11EdgeS005G026082F04LogK : Rat) * L2.lo))) = N3.frac (3390809413313) 1099511627776 := root129_rdn_cert (3390809413313 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (136792851454268576057091396012481894560271242016897222331317096249137768536375676755545647980442946249620310009214521652007557811996435184163312777979494400000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((3390809415060 : Int)-1) * 136792851454268576057091396012481894560271242016897222331317096249137768536375676755545647980442946249620310009214521652007557811996435184163312777979494400000000000000000000 < (421858647881824087589143040546180768901467951816519534408428185754714063117878116335810475716771641917974828393141150814482604046340870162883345531750239137193073693873100671 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (421858647881824087589143040546180768901467951816519534408428185754714063117878116335810475716771641917974828393141150814482604046340870162883345531750239137193073693873100671 : Int) * 1099511627776 ≤ (3390809415060 : Int) * 136792851454268576057091396012481894560271242016897222331317096249137768536375676755545647980442946249620310009214521652007557811996435184163312777979494400000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G026082F04LogY * q11EdgeS005G026082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G026082F04LogY) * q11EdgeS005G026082F04LogP6) / ((1 : Rat) - (q11EdgeS005G026082F04LogY ^ 2))))) + ((q11EdgeS005G026082F04LogUp - q11EdgeS005G026082F04LogDown) / q11EdgeS005G026082F04LogDown)) + ((q11EdgeS005G026082F04LogK : Rat) * L2.hi))) = N3.frac (3390809415060) 1099511627776 := root129_rup_cert (3390809415060 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G026082F04LogPositive.lo = N3.frac (3390809413313) (1099511627776) := by simp only [q11EdgeS005G026082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G026082F04LogPositive.hi = N3.frac (847702353765) (274877906944) := by simp only [q11EdgeS005G026082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (3390809413313 : Int) * 1099511627776 = (3390809413313 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G026082F04LogY * q11EdgeS005G026082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G026082F04LogY) * q11EdgeS005G026082F04LogP6) / ((1 : Rat) - (q11EdgeS005G026082F04LogY ^ 2))))) + ((q11EdgeS005G026082F04LogK : Rat) * L2.lo))) = q11EdgeS005G026082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (3390809415060 : Int) * 274877906944 = (847702353765 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G026082F04LogY * q11EdgeS005G026082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G026082F04LogY) * q11EdgeS005G026082F04LogP6) / ((1 : Rat) - (q11EdgeS005G026082F04LogY ^ 2))))) + ((q11EdgeS005G026082F04LogUp - q11EdgeS005G026082F04LogDown) / q11EdgeS005G026082F04LogDown)) + ((q11EdgeS005G026082F04LogK : Rat) * L2.hi))) = q11EdgeS005G026082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G026082F04LogValue : QI := ⟨((3390809413313 : Rat) / 1099511627776), ((847702353765 : Rat) / 274877906944)⟩
theorem q11EdgeS005G026082F04LogValue_exact : logI q11EdgeS005G026082F04LogArgument = q11EdgeS005G026082F04LogValue := by
  refine q11LogI082_exact q11EdgeS005G026082F04LogArgument q11EdgeS005G026082F04LogK q11EdgeS005G026082F04LogPositive q11EdgeS005G026082F04LogValue q11EdgeS005G026082F04LogK_exact q11EdgeS005G026082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G026082F04LogArgument = N3.frac (3047611743559775721823953625292123132522084921) (139517540416232055270338490418914648025000000) := by simp only [q11EdgeS005G026082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (139517540416232055270338490418914648025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 139517540416232055270338490418914648025000000 < (3047611743559775721823953625292123132522084921 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G026082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G026082F04LogPositive.lo = N3.frac (3390809413313) (1099511627776) := by simp only [q11EdgeS005G026082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G026082F04LogPositive.hi = N3.frac (847702353765) (274877906944) := by simp only [q11EdgeS005G026082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G026082F04LogValue.lo = N3.frac (3390809413313) (1099511627776) := by simp only [q11EdgeS005G026082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G026082F04LogValue.hi = N3.frac (847702353765) (274877906944) := by simp only [q11EdgeS005G026082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3390809413313 : Int) * 1099511627776 = (3390809413313 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G026082F04LogPositive.lo = q11EdgeS005G026082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (847702353765 : Int) * 274877906944 = (847702353765 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeS005G026082F04LogPositive.hi = q11EdgeS005G026082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G026082F04AtanMagnitude : Rat := ((54574518996410652021589 : Rat) / 8320674243725000000000)
def q11EdgeS005G026082F04AtanReduced : Rat := ((8320674243725000000000 : Rat) / 54574518996410652021589)
def q11EdgeS005G026082F04AtanRatio : Rat := ((-21291822021510652021589 : Rat) / 226618750229367608086356)
def q11EdgeS005G026082F04AtanDown : Rat := ((-103303922847 : Rat) / 1099511627776)
def q11EdgeS005G026082F04AtanUp : Rat := ((-51651961423 : Rat) / 549755813888)
def q11EdgeS005G026082F04AtanIndex : Nat := 1
theorem q11EdgeS005G026082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G026082F04AtanArgument = q11EdgeS005G026082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS005G026082F04AtanArgument = N3.frac (54574518996410652021589) (8320674243725000000000) := by simp only [q11EdgeS005G026082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (8320674243725000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 8320674243725000000000 ≤ (54574518996410652021589 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G026082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G026082F04AtanMagnitude = N3.frac (54574518996410652021589) (8320674243725000000000) := by simp only [q11EdgeS005G026082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (54574518996410652021589 : Int) * 8320674243725000000000 = (54574518996410652021589 : Int) * 8320674243725000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G026082F04AtanArgument = q11EdgeS005G026082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G026082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS005G026082F04AtanMagnitude = q11EdgeS005G026082F04AtanReduced := by
  have hBridge1 : q11EdgeS005G026082F04AtanMagnitude = N3.frac (54574518996410652021589) (8320674243725000000000) := by simp only [q11EdgeS005G026082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (8320674243725000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 8320674243725000000000 < (54574518996410652021589 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G026082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (54574518996410652021589 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (54574518996410652021589 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 8320674243725000000000 * (54574518996410652021589 : Int) = (8320674243725000000000 : Int) * 1 * (54574518996410652021589 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G026082F04AtanMagnitude) = N3.frac (8320674243725000000000) (54574518996410652021589) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G026082F04AtanReduced = N3.frac (8320674243725000000000) (54574518996410652021589) := by simp only [q11EdgeS005G026082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (54574518996410652021589 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (54574518996410652021589 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (8320674243725000000000 : Int) * 54574518996410652021589 = (8320674243725000000000 : Int) * 54574518996410652021589 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G026082F04AtanMagnitude) = q11EdgeS005G026082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G026082F04AtanIndex_exact : atIdx q11EdgeS005G026082F04AtanReduced = q11EdgeS005G026082F04AtanIndex := by
  have hBridge1 : q11EdgeS005G026082F04AtanReduced = N3.frac (8320674243725000000000) (54574518996410652021589) := by simp only [q11EdgeS005G026082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (54574518996410652021589 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 54574518996410652021589 ≤ (8320674243725000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G026082F04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (54574518996410652021589 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (8320674243725000000000 : Int) * 8 < (3 : Int) * 54574518996410652021589 := by decide +kernel
  have hBridge25 : q11EdgeS005G026082F04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G026082F04AtanIndex]
theorem q11EdgeS005G026082F04AtanRatio_exact : (q11EdgeS005G026082F04AtanReduced - (q11EdgeS005G026082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS005G026082F04AtanReduced * ((q11EdgeS005G026082F04AtanIndex : Rat) / 4)) = q11EdgeS005G026082F04AtanRatio := by
  have hBridge1 : q11EdgeS005G026082F04AtanReduced = N3.frac (8320674243725000000000) (54574518996410652021589) := by simp only [q11EdgeS005G026082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G026082F04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G026082F04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G026082F04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G026082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (54574518996410652021589 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (218298075985642608086356 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((8320674243725000000000 : Int) * 4 - (1 : Int) * 54574518996410652021589) * (218298075985642608086356 : Int) = (-21291822021510652021589 : Int) * 54574518996410652021589 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G026082F04AtanReduced - ((q11EdgeS005G026082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-21291822021510652021589) (218298075985642608086356) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (54574518996410652021589 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (54574518996410652021589 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (8320674243725000000000 : Int) * (1 : Int) * (54574518996410652021589 : Int) = (2080168560931250000000 : Int) * 54574518996410652021589 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G026082F04AtanReduced * ((q11EdgeS005G026082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (2080168560931250000000) (54574518996410652021589) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (54574518996410652021589 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (54574518996410652021589 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 54574518996410652021589 + (2080168560931250000000 : Int) * 1) * (54574518996410652021589 : Int) = (56654687557341902021589 : Int) * 1 * 54574518996410652021589 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G026082F04AtanReduced * ((q11EdgeS005G026082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (56654687557341902021589) (54574518996410652021589) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (218298075985642608086356 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (54574518996410652021589 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (226618750229367608086356 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (56654687557341902021589 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-21291822021510652021589 : Int) * 54574518996410652021589 * (226618750229367608086356 : Int) = (-21291822021510652021589 : Int) * 218298075985642608086356 * (56654687557341902021589 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G026082F04AtanReduced - ((q11EdgeS005G026082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G026082F04AtanReduced * ((q11EdgeS005G026082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-21291822021510652021589) (226618750229367608086356) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G026082F04AtanRatio = N3.frac (-21291822021510652021589) (226618750229367608086356) := by simp only [q11EdgeS005G026082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (226618750229367608086356 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (226618750229367608086356 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-21291822021510652021589 : Int) * 226618750229367608086356 = (-21291822021510652021589 : Int) * 226618750229367608086356 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G026082F04AtanReduced - ((q11EdgeS005G026082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G026082F04AtanReduced * ((q11EdgeS005G026082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G026082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G026082F04AtanDown_exact : rdn q11EdgeS005G026082F04AtanRatio = q11EdgeS005G026082F04AtanDown := by
  have hBridge1 : q11EdgeS005G026082F04AtanRatio = N3.frac (-21291822021510652021589) (226618750229367608086356) := by simp only [q11EdgeS005G026082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (226618750229367608086356 : Nat) := by decide +kernel
  have hInt3 : (-103303922847 : Int) * 226618750229367608086356 ≤ (-21291822021510652021589 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-21291822021510652021589 : Int) * 1099511627776 < ((-103303922847 : Int)+1) * 226618750229367608086356 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G026082F04AtanRatio) = N3.frac (-103303922847) 1099511627776 := root129_rdn_cert (-103303922847 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G026082F04AtanDown = N3.frac (-103303922847) (1099511627776) := by simp only [q11EdgeS005G026082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-103303922847 : Int) * 1099511627776 = (-103303922847 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G026082F04AtanRatio) = q11EdgeS005G026082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G026082F04AtanUp_exact : rup q11EdgeS005G026082F04AtanRatio = q11EdgeS005G026082F04AtanUp := by
  have hBridge1 : q11EdgeS005G026082F04AtanRatio = N3.frac (-21291822021510652021589) (226618750229367608086356) := by simp only [q11EdgeS005G026082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (226618750229367608086356 : Nat) := by decide +kernel
  have hInt3 : ((-103303922846 : Int)-1) * 226618750229367608086356 < (-21291822021510652021589 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-21291822021510652021589 : Int) * 1099511627776 ≤ (-103303922846 : Int) * 226618750229367608086356 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G026082F04AtanRatio) = N3.frac (-103303922846) 1099511627776 := root129_rup_cert (-103303922846 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G026082F04AtanUp = N3.frac (-51651961423) (549755813888) := by simp only [q11EdgeS005G026082F04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-103303922846 : Int) * 549755813888 = (-51651961423 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G026082F04AtanRatio) = q11EdgeS005G026082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G026082F04AtanH0 : Rat := ((991256291020967920682226467774681210719686271025099617268082232919563062374843783796983263444048930712702026431520846026397 : Rat) / (385 * 2 ^ 400))
def q11EdgeS005G026082F04AtanH1 : Rat := ((818026719120607623180126932459362348130522892404637631227140496695887564479266419826957964004508521 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS005G026082F04AtanH2 : Rat := ((135195252117117206782982949277395238365475864814079166366117017852090332957 : Rat) / (385 * 2 ^ 240))
def q11EdgeS005G026082F04AtanH3 : Rat := ((15966937467333068347283665826064802895786247906951 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G026082F04AtanH4 : Rat := ((13202138711480710564499255 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G026082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G026082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G026082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G026082F04AtanP1 : Rat := ((10671700475578928585409 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G026082F04AtanP2 : Rat := ((113885191040471530545135765045553665807697281 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G026082F04AtanP3 : Rat := ((1215348647387997169290596256822956035121669704495152993313025572929 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G026082F04AtanP4 : Rat := ((12969836738324696974028186230953863097920703670224821397161796801229298372544627734792961 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G026082F04AtanP5 : Rat := ((138410212888560728637871652979961521192345476201895549285938840859990738015833609615151063148582671923220506049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G026082F04AtanP6 : Rat := ((1477072334707834278624854024483603882674265447635006270751523303258994180572735696235320638857902441422252833772653262301528697639041 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G026082F04AtanH6_exact : hsum (-q11EdgeS005G026082F04AtanDown ^ 2) 6 0 = q11EdgeS005G026082F04AtanH6 := by
  have hBridge1 : q11EdgeS005G026082F04AtanDown = N3.frac (-103303922847) (1099511627776) := by simp only [q11EdgeS005G026082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-103303922847 : Int) * (-103303922847 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10671700475578928585409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G026082F04AtanDown * q11EdgeS005G026082F04AtanDown) = N3.frac (10671700475578928585409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082F04AtanDown ^ 2) = (q11EdgeS005G026082F04AtanDown * q11EdgeS005G026082F04AtanDown) := pow_two q11EdgeS005G026082F04AtanDown
  have hBridge8 : (q11EdgeS005G026082F04AtanDown ^ 2) = N3.frac (10671700475578928585409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082F04AtanDown ^ 2)) = N3.frac (-10671700475578928585409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10671700475578928585409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082F04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G026082F04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G026082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G026082F04AtanH5_exact : hsum (-q11EdgeS005G026082F04AtanDown ^ 2) 5 1 = q11EdgeS005G026082F04AtanH5 := by
  have hBridge1 : q11EdgeS005G026082F04AtanDown = N3.frac (-103303922847) (1099511627776) := by simp only [q11EdgeS005G026082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-103303922847 : Int) * (-103303922847 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10671700475578928585409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G026082F04AtanDown * q11EdgeS005G026082F04AtanDown) = N3.frac (10671700475578928585409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082F04AtanDown ^ 2) = (q11EdgeS005G026082F04AtanDown * q11EdgeS005G026082F04AtanDown) := pow_two q11EdgeS005G026082F04AtanDown
  have hBridge8 : (q11EdgeS005G026082F04AtanDown ^ 2) = N3.frac (10671700475578928585409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082F04AtanDown ^ 2)) = N3.frac (-10671700475578928585409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10671700475578928585409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082F04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G026082F04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G026082F04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G026082F04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-10671700475578928585409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G026082F04AtanDown ^ 2)) * q11EdgeS005G026082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G026082F04AtanDown ^ 2)) * q11EdgeS005G026082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G026082F04AtanDown ^ 2)) * q11EdgeS005G026082F04AtanH6)) = q11EdgeS005G026082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G026082F04AtanDown ^ 2) 5 0 q11EdgeS005G026082F04AtanH6 q11EdgeS005G026082F04AtanH5 q11EdgeS005G026082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7a8c8a1ae88b9cc0 : q11EdgeS005G026082F04AtanH4 = N3.frac (13202138711480710564499255) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G026082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082F04AtanH4_exact : hsum (-q11EdgeS005G026082F04AtanDown ^ 2) 4 2 = q11EdgeS005G026082F04AtanH4 := by
  have hBridge1 : q11EdgeS005G026082F04AtanDown = N3.frac (-103303922847) (1099511627776) := by simp only [q11EdgeS005G026082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-103303922847 : Int) * (-103303922847 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10671700475578928585409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G026082F04AtanDown * q11EdgeS005G026082F04AtanDown) = N3.frac (10671700475578928585409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082F04AtanDown ^ 2) = (q11EdgeS005G026082F04AtanDown * q11EdgeS005G026082F04AtanDown) := pow_two q11EdgeS005G026082F04AtanDown
  have hBridge8 : (q11EdgeS005G026082F04AtanDown ^ 2) = N3.frac (10671700475578928585409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082F04AtanDown ^ 2)) = N3.frac (-10671700475578928585409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10671700475578928585409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082F04AtanH4 = N3.frac (13202138711480710564499255) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7a8c8a1ae88b9cc0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G026082F04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G026082F04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10671700475578928585409 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-10671700475578928585409 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G026082F04AtanDown ^ 2)) * q11EdgeS005G026082F04AtanH5) = N3.frac (-10671700475578928585409) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-10671700475578928585409 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13202138711480710564499255 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G026082F04AtanDown ^ 2)) * q11EdgeS005G026082F04AtanH5)) = N3.frac (13202138711480710564499255) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13202138711480710564499255 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13202138711480710564499255 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G026082F04AtanDown ^ 2)) * q11EdgeS005G026082F04AtanH5)) = q11EdgeS005G026082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G026082F04AtanDown ^ 2) 4 1 q11EdgeS005G026082F04AtanH5 q11EdgeS005G026082F04AtanH4 q11EdgeS005G026082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8771e3acd8dfe135 : q11EdgeS005G026082F04AtanH3 = N3.frac (15966937467333068347283665826064802895786247906951) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G026082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082F04AtanH3_exact : hsum (-q11EdgeS005G026082F04AtanDown ^ 2) 3 3 = q11EdgeS005G026082F04AtanH3 := by
  have hBridge1 : q11EdgeS005G026082F04AtanDown = N3.frac (-103303922847) (1099511627776) := by simp only [q11EdgeS005G026082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-103303922847 : Int) * (-103303922847 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10671700475578928585409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G026082F04AtanDown * q11EdgeS005G026082F04AtanDown) = N3.frac (10671700475578928585409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082F04AtanDown ^ 2) = (q11EdgeS005G026082F04AtanDown * q11EdgeS005G026082F04AtanDown) := pow_two q11EdgeS005G026082F04AtanDown
  have hBridge8 : (q11EdgeS005G026082F04AtanDown ^ 2) = N3.frac (10671700475578928585409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082F04AtanDown ^ 2)) = N3.frac (-10671700475578928585409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10671700475578928585409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082F04AtanH3 = N3.frac (15966937467333068347283665826064802895786247906951) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8771e3acd8dfe135
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G026082F04AtanH4 = N3.frac (13202138711480710564499255) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7a8c8a1ae88b9cc0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10671700475578928585409 : Int) * (13202138711480710564499255 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-15654363329551964708123904830615760061287152255 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G026082F04AtanDown ^ 2)) * q11EdgeS005G026082F04AtanH4) = N3.frac (-15654363329551964708123904830615760061287152255) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-15654363329551964708123904830615760061287152255 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15966937467333068347283665826064802895786247906951 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G026082F04AtanDown ^ 2)) * q11EdgeS005G026082F04AtanH4)) = N3.frac (15966937467333068347283665826064802895786247906951) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15966937467333068347283665826064802895786247906951 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15966937467333068347283665826064802895786247906951 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G026082F04AtanDown ^ 2)) * q11EdgeS005G026082F04AtanH4)) = q11EdgeS005G026082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G026082F04AtanDown ^ 2) 3 2 q11EdgeS005G026082F04AtanH4 q11EdgeS005G026082F04AtanH3 q11EdgeS005G026082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_28795d33750aae52 : q11EdgeS005G026082F04AtanH2 = N3.frac (135195252117117206782982949277395238365475864814079166366117017852090332957) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G026082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082F04AtanH2_exact : hsum (-q11EdgeS005G026082F04AtanDown ^ 2) 2 4 = q11EdgeS005G026082F04AtanH2 := by
  have hBridge1 : q11EdgeS005G026082F04AtanDown = N3.frac (-103303922847) (1099511627776) := by simp only [q11EdgeS005G026082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-103303922847 : Int) * (-103303922847 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10671700475578928585409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G026082F04AtanDown * q11EdgeS005G026082F04AtanDown) = N3.frac (10671700475578928585409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082F04AtanDown ^ 2) = (q11EdgeS005G026082F04AtanDown * q11EdgeS005G026082F04AtanDown) := pow_two q11EdgeS005G026082F04AtanDown
  have hBridge8 : (q11EdgeS005G026082F04AtanDown ^ 2) = N3.frac (10671700475578928585409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082F04AtanDown ^ 2)) = N3.frac (-10671700475578928585409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10671700475578928585409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082F04AtanH2 = N3.frac (135195252117117206782982949277395238365475864814079166366117017852090332957) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_28795d33750aae52
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G026082F04AtanH3 = N3.frac (15966937467333068347283665826064802895786247906951) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8771e3acd8dfe135
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-10671700475578928585409 : Int) * (15966937467333068347283665826064802895786247906951 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-170394374163677318986191655961897470648079049068698681849331929488277959 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G026082F04AtanDown ^ 2)) * q11EdgeS005G026082F04AtanH3) = N3.frac (-170394374163677318986191655961897470648079049068698681849331929488277959) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-170394374163677318986191655961897470648079049068698681849331929488277959 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135195252117117206782982949277395238365475864814079166366117017852090332957 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G026082F04AtanDown ^ 2)) * q11EdgeS005G026082F04AtanH3)) = N3.frac (135195252117117206782982949277395238365475864814079166366117017852090332957) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135195252117117206782982949277395238365475864814079166366117017852090332957 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135195252117117206782982949277395238365475864814079166366117017852090332957 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G026082F04AtanDown ^ 2)) * q11EdgeS005G026082F04AtanH3)) = q11EdgeS005G026082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G026082F04AtanDown ^ 2) 2 3 q11EdgeS005G026082F04AtanH3 q11EdgeS005G026082F04AtanH2 q11EdgeS005G026082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1c82abd09312ceaf : q11EdgeS005G026082F04AtanH1 = N3.frac (818026719120607623180126932459362348130522892404637631227140496695887564479266419826957964004508521) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G026082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082F04AtanH1_exact : hsum (-q11EdgeS005G026082F04AtanDown ^ 2) 1 5 = q11EdgeS005G026082F04AtanH1 := by
  have hBridge1 : q11EdgeS005G026082F04AtanDown = N3.frac (-103303922847) (1099511627776) := by simp only [q11EdgeS005G026082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-103303922847 : Int) * (-103303922847 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10671700475578928585409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G026082F04AtanDown * q11EdgeS005G026082F04AtanDown) = N3.frac (10671700475578928585409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082F04AtanDown ^ 2) = (q11EdgeS005G026082F04AtanDown * q11EdgeS005G026082F04AtanDown) := pow_two q11EdgeS005G026082F04AtanDown
  have hBridge8 : (q11EdgeS005G026082F04AtanDown ^ 2) = N3.frac (10671700475578928585409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082F04AtanDown ^ 2)) = N3.frac (-10671700475578928585409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10671700475578928585409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082F04AtanH1 = N3.frac (818026719120607623180126932459362348130522892404637631227140496695887564479266419826957964004508521) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1c82abd09312ceaf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G026082F04AtanH2 = N3.frac (135195252117117206782982949277395238365475864814079166366117017852090332957) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_28795d33750aae52
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-10671700475578928585409 : Int) * (135195252117117206782982949277395238365475864814079166366117017852090332957 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-1442763236314252847318808138638405330506116234224561734156840771889009982093397310627479822024413 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G026082F04AtanDown ^ 2)) * q11EdgeS005G026082F04AtanH2) = N3.frac (-1442763236314252847318808138638405330506116234224561734156840771889009982093397310627479822024413) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-1442763236314252847318808138638405330506116234224561734156840771889009982093397310627479822024413 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (818026719120607623180126932459362348130522892404637631227140496695887564479266419826957964004508521 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G026082F04AtanDown ^ 2)) * q11EdgeS005G026082F04AtanH2)) = N3.frac (818026719120607623180126932459362348130522892404637631227140496695887564479266419826957964004508521) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (818026719120607623180126932459362348130522892404637631227140496695887564479266419826957964004508521 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (818026719120607623180126932459362348130522892404637631227140496695887564479266419826957964004508521 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G026082F04AtanDown ^ 2)) * q11EdgeS005G026082F04AtanH2)) = q11EdgeS005G026082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G026082F04AtanDown ^ 2) 1 4 q11EdgeS005G026082F04AtanH2 q11EdgeS005G026082F04AtanH1 q11EdgeS005G026082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3537ac07036ea39f : q11EdgeS005G026082F04AtanH0 = N3.frac (991256291020967920682226467774681210719686271025099617268082232919563062374843783796983263444048930712702026431520846026397) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G026082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082F04AtanH0_exact : hsum (-q11EdgeS005G026082F04AtanDown ^ 2) 0 6 = q11EdgeS005G026082F04AtanH0 := by
  have hBridge1 : q11EdgeS005G026082F04AtanDown = N3.frac (-103303922847) (1099511627776) := by simp only [q11EdgeS005G026082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-103303922847 : Int) * (-103303922847 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10671700475578928585409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G026082F04AtanDown * q11EdgeS005G026082F04AtanDown) = N3.frac (10671700475578928585409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082F04AtanDown ^ 2) = (q11EdgeS005G026082F04AtanDown * q11EdgeS005G026082F04AtanDown) := pow_two q11EdgeS005G026082F04AtanDown
  have hBridge8 : (q11EdgeS005G026082F04AtanDown ^ 2) = N3.frac (10671700475578928585409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082F04AtanDown ^ 2)) = N3.frac (-10671700475578928585409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10671700475578928585409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082F04AtanH0 = N3.frac (991256291020967920682226467774681210719686271025099617268082232919563062374843783796983263444048930712702026431520846026397) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3537ac07036ea39f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G026082F04AtanH1 = N3.frac (818026719120607623180126932459362348130522892404637631227140496695887564479266419826957964004508521) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1c82abd09312ceaf
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-10671700475578928585409 : Int) * (818026719120607623180126932459362348130522892404637631227140496695887564479266419826957964004508521 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-2909912042491886335302413446478360897250459214151435171721619348586272101640076135430197568804134390120694777986938923363 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G026082F04AtanDown ^ 2)) * q11EdgeS005G026082F04AtanH1) = N3.frac (-2909912042491886335302413446478360897250459214151435171721619348586272101640076135430197568804134390120694777986938923363) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-2909912042491886335302413446478360897250459214151435171721619348586272101640076135430197568804134390120694777986938923363 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (991256291020967920682226467774681210719686271025099617268082232919563062374843783796983263444048930712702026431520846026397 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G026082F04AtanDown ^ 2)) * q11EdgeS005G026082F04AtanH1)) = N3.frac (991256291020967920682226467774681210719686271025099617268082232919563062374843783796983263444048930712702026431520846026397) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (991256291020967920682226467774681210719686271025099617268082232919563062374843783796983263444048930712702026431520846026397 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (991256291020967920682226467774681210719686271025099617268082232919563062374843783796983263444048930712702026431520846026397 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G026082F04AtanDown ^ 2)) * q11EdgeS005G026082F04AtanH1)) = q11EdgeS005G026082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G026082F04AtanDown ^ 2) 0 5 q11EdgeS005G026082F04AtanH1 q11EdgeS005G026082F04AtanH0 q11EdgeS005G026082F04AtanH1_exact hBridge33
theorem q11EdgeS005G026082F04AtanP0_exact : (q11EdgeS005G026082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G026082F04AtanP0 := by
  have hBridge1 : q11EdgeS005G026082F04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G026082F04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G026082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_637f9fe77955bc8f : q11EdgeS005G026082F04AtanP1 = N3.frac (10671700475578928585409) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G026082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082F04AtanP1_exact : (q11EdgeS005G026082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G026082F04AtanP1 := by
  have hBridge1 : q11EdgeS005G026082F04AtanP1 = N3.frac (10671700475578928585409) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_637f9fe77955bc8f
  have hBridge2 : q11EdgeS005G026082F04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G026082F04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082F04AtanDown = N3.frac (-103303922847) (1099511627776) := by simp only [q11EdgeS005G026082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-103303922847 : Int) * (-103303922847 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10671700475578928585409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G026082F04AtanDown * q11EdgeS005G026082F04AtanDown) = N3.frac (10671700475578928585409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082F04AtanDown ^ 2) = (q11EdgeS005G026082F04AtanDown * q11EdgeS005G026082F04AtanDown) := pow_two q11EdgeS005G026082F04AtanDown
  have hBridge10 : (q11EdgeS005G026082F04AtanDown ^ 2) = N3.frac (10671700475578928585409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (10671700475578928585409 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10671700475578928585409 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G026082F04AtanP0 * (q11EdgeS005G026082F04AtanDown ^ 2)) = N3.frac (10671700475578928585409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10671700475578928585409 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (10671700475578928585409 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082F04AtanP0 * (q11EdgeS005G026082F04AtanDown ^ 2)) = q11EdgeS005G026082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082F04AtanDown ^ 2) 0 q11EdgeS005G026082F04AtanP0 q11EdgeS005G026082F04AtanP1 q11EdgeS005G026082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7387b4333882071c : q11EdgeS005G026082F04AtanP2 = N3.frac (113885191040471530545135765045553665807697281) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G026082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082F04AtanP2_exact : (q11EdgeS005G026082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G026082F04AtanP2 := by
  have hBridge1 : q11EdgeS005G026082F04AtanP2 = N3.frac (113885191040471530545135765045553665807697281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7387b4333882071c
  have hBridge2 : q11EdgeS005G026082F04AtanP1 = N3.frac (10671700475578928585409) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_637f9fe77955bc8f
  have hBridge3 : q11EdgeS005G026082F04AtanDown = N3.frac (-103303922847) (1099511627776) := by simp only [q11EdgeS005G026082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-103303922847 : Int) * (-103303922847 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10671700475578928585409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G026082F04AtanDown * q11EdgeS005G026082F04AtanDown) = N3.frac (10671700475578928585409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082F04AtanDown ^ 2) = (q11EdgeS005G026082F04AtanDown * q11EdgeS005G026082F04AtanDown) := pow_two q11EdgeS005G026082F04AtanDown
  have hBridge10 : (q11EdgeS005G026082F04AtanDown ^ 2) = N3.frac (10671700475578928585409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10671700475578928585409 : Int) * (10671700475578928585409 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (113885191040471530545135765045553665807697281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G026082F04AtanP1 * (q11EdgeS005G026082F04AtanDown ^ 2)) = N3.frac (113885191040471530545135765045553665807697281) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (113885191040471530545135765045553665807697281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (113885191040471530545135765045553665807697281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082F04AtanP1 * (q11EdgeS005G026082F04AtanDown ^ 2)) = q11EdgeS005G026082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082F04AtanDown ^ 2) 1 q11EdgeS005G026082F04AtanP1 q11EdgeS005G026082F04AtanP2 q11EdgeS005G026082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1699befaf15024a4 : q11EdgeS005G026082F04AtanP3 = N3.frac (1215348647387997169290596256822956035121669704495152993313025572929) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G026082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082F04AtanP3_exact : (q11EdgeS005G026082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G026082F04AtanP3 := by
  have hBridge1 : q11EdgeS005G026082F04AtanP3 = N3.frac (1215348647387997169290596256822956035121669704495152993313025572929) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1699befaf15024a4
  have hBridge2 : q11EdgeS005G026082F04AtanP2 = N3.frac (113885191040471530545135765045553665807697281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7387b4333882071c
  have hBridge3 : q11EdgeS005G026082F04AtanDown = N3.frac (-103303922847) (1099511627776) := by simp only [q11EdgeS005G026082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-103303922847 : Int) * (-103303922847 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10671700475578928585409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G026082F04AtanDown * q11EdgeS005G026082F04AtanDown) = N3.frac (10671700475578928585409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082F04AtanDown ^ 2) = (q11EdgeS005G026082F04AtanDown * q11EdgeS005G026082F04AtanDown) := pow_two q11EdgeS005G026082F04AtanDown
  have hBridge10 : (q11EdgeS005G026082F04AtanDown ^ 2) = N3.frac (10671700475578928585409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (113885191040471530545135765045553665807697281 : Int) * (10671700475578928585409 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1215348647387997169290596256822956035121669704495152993313025572929 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G026082F04AtanP2 * (q11EdgeS005G026082F04AtanDown ^ 2)) = N3.frac (1215348647387997169290596256822956035121669704495152993313025572929) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1215348647387997169290596256822956035121669704495152993313025572929 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1215348647387997169290596256822956035121669704495152993313025572929 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082F04AtanP2 * (q11EdgeS005G026082F04AtanDown ^ 2)) = q11EdgeS005G026082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082F04AtanDown ^ 2) 2 q11EdgeS005G026082F04AtanP2 q11EdgeS005G026082F04AtanP3 q11EdgeS005G026082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_45f707515904e3ae : q11EdgeS005G026082F04AtanP4 = N3.frac (12969836738324696974028186230953863097920703670224821397161796801229298372544627734792961) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G026082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082F04AtanP4_exact : (q11EdgeS005G026082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G026082F04AtanP4 := by
  have hBridge1 : q11EdgeS005G026082F04AtanP4 = N3.frac (12969836738324696974028186230953863097920703670224821397161796801229298372544627734792961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_45f707515904e3ae
  have hBridge2 : q11EdgeS005G026082F04AtanP3 = N3.frac (1215348647387997169290596256822956035121669704495152993313025572929) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1699befaf15024a4
  have hBridge3 : q11EdgeS005G026082F04AtanDown = N3.frac (-103303922847) (1099511627776) := by simp only [q11EdgeS005G026082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-103303922847 : Int) * (-103303922847 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10671700475578928585409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G026082F04AtanDown * q11EdgeS005G026082F04AtanDown) = N3.frac (10671700475578928585409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082F04AtanDown ^ 2) = (q11EdgeS005G026082F04AtanDown * q11EdgeS005G026082F04AtanDown) := pow_two q11EdgeS005G026082F04AtanDown
  have hBridge10 : (q11EdgeS005G026082F04AtanDown ^ 2) = N3.frac (10671700475578928585409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1215348647387997169290596256822956035121669704495152993313025572929 : Int) * (10671700475578928585409 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (12969836738324696974028186230953863097920703670224821397161796801229298372544627734792961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G026082F04AtanP3 * (q11EdgeS005G026082F04AtanDown ^ 2)) = N3.frac (12969836738324696974028186230953863097920703670224821397161796801229298372544627734792961) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12969836738324696974028186230953863097920703670224821397161796801229298372544627734792961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (12969836738324696974028186230953863097920703670224821397161796801229298372544627734792961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082F04AtanP3 * (q11EdgeS005G026082F04AtanDown ^ 2)) = q11EdgeS005G026082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082F04AtanDown ^ 2) 3 q11EdgeS005G026082F04AtanP3 q11EdgeS005G026082F04AtanP4 q11EdgeS005G026082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8813c40e56ed01f8 : q11EdgeS005G026082F04AtanP5 = N3.frac (138410212888560728637871652979961521192345476201895549285938840859990738015833609615151063148582671923220506049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G026082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082F04AtanP5_exact : (q11EdgeS005G026082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G026082F04AtanP5 := by
  have hBridge1 : q11EdgeS005G026082F04AtanP5 = N3.frac (138410212888560728637871652979961521192345476201895549285938840859990738015833609615151063148582671923220506049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8813c40e56ed01f8
  have hBridge2 : q11EdgeS005G026082F04AtanP4 = N3.frac (12969836738324696974028186230953863097920703670224821397161796801229298372544627734792961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_45f707515904e3ae
  have hBridge3 : q11EdgeS005G026082F04AtanDown = N3.frac (-103303922847) (1099511627776) := by simp only [q11EdgeS005G026082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-103303922847 : Int) * (-103303922847 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10671700475578928585409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G026082F04AtanDown * q11EdgeS005G026082F04AtanDown) = N3.frac (10671700475578928585409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082F04AtanDown ^ 2) = (q11EdgeS005G026082F04AtanDown * q11EdgeS005G026082F04AtanDown) := pow_two q11EdgeS005G026082F04AtanDown
  have hBridge10 : (q11EdgeS005G026082F04AtanDown ^ 2) = N3.frac (10671700475578928585409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12969836738324696974028186230953863097920703670224821397161796801229298372544627734792961 : Int) * (10671700475578928585409 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (138410212888560728637871652979961521192345476201895549285938840859990738015833609615151063148582671923220506049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G026082F04AtanP4 * (q11EdgeS005G026082F04AtanDown ^ 2)) = N3.frac (138410212888560728637871652979961521192345476201895549285938840859990738015833609615151063148582671923220506049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (138410212888560728637871652979961521192345476201895549285938840859990738015833609615151063148582671923220506049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (138410212888560728637871652979961521192345476201895549285938840859990738015833609615151063148582671923220506049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082F04AtanP4 * (q11EdgeS005G026082F04AtanDown ^ 2)) = q11EdgeS005G026082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082F04AtanDown ^ 2) 4 q11EdgeS005G026082F04AtanP4 q11EdgeS005G026082F04AtanP5 q11EdgeS005G026082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_25fb8fdfcb28144b : q11EdgeS005G026082F04AtanP6 = N3.frac (1477072334707834278624854024483603882674265447635006270751523303258994180572735696235320638857902441422252833772653262301528697639041) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G026082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082F04AtanP6_exact : (q11EdgeS005G026082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G026082F04AtanP6 := by
  have hBridge1 : q11EdgeS005G026082F04AtanP6 = N3.frac (1477072334707834278624854024483603882674265447635006270751523303258994180572735696235320638857902441422252833772653262301528697639041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_25fb8fdfcb28144b
  have hBridge2 : q11EdgeS005G026082F04AtanP5 = N3.frac (138410212888560728637871652979961521192345476201895549285938840859990738015833609615151063148582671923220506049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8813c40e56ed01f8
  have hBridge3 : q11EdgeS005G026082F04AtanDown = N3.frac (-103303922847) (1099511627776) := by simp only [q11EdgeS005G026082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-103303922847 : Int) * (-103303922847 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10671700475578928585409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G026082F04AtanDown * q11EdgeS005G026082F04AtanDown) = N3.frac (10671700475578928585409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082F04AtanDown ^ 2) = (q11EdgeS005G026082F04AtanDown * q11EdgeS005G026082F04AtanDown) := pow_two q11EdgeS005G026082F04AtanDown
  have hBridge10 : (q11EdgeS005G026082F04AtanDown ^ 2) = N3.frac (10671700475578928585409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (138410212888560728637871652979961521192345476201895549285938840859990738015833609615151063148582671923220506049 : Int) * (10671700475578928585409 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1477072334707834278624854024483603882674265447635006270751523303258994180572735696235320638857902441422252833772653262301528697639041 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G026082F04AtanP5 * (q11EdgeS005G026082F04AtanDown ^ 2)) = N3.frac (1477072334707834278624854024483603882674265447635006270751523303258994180572735696235320638857902441422252833772653262301528697639041) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1477072334707834278624854024483603882674265447635006270751523303258994180572735696235320638857902441422252833772653262301528697639041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1477072334707834278624854024483603882674265447635006270751523303258994180572735696235320638857902441422252833772653262301528697639041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082F04AtanP5 * (q11EdgeS005G026082F04AtanDown ^ 2)) = q11EdgeS005G026082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082F04AtanDown ^ 2) 5 q11EdgeS005G026082F04AtanP5 q11EdgeS005G026082F04AtanP6 q11EdgeS005G026082F04AtanP5_exact hBridge19
def q11EdgeS005G026082F04AtanSeries : QI := ⟨((-1609332477234219836708898150062630899214375729147359251368250960843645419763361304692524209924011994715290659500122190906175167298771974406743665834521094435487 : Rat) / (5005 * 2 ^ 520)), ((-1609332477218477992942358454814659751736781475205413052856679919086659580232295075056494977931840438047900561886383455361272014638998851708310911857023428414817 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS005G026082F04AtanShifted : QI := ⟨((247878477925050070119852511197533425379315507570046910101880356630386540834655545195320168494794597045475771516875999225867450758548166303416763947643790113028385816194114961 : Rat) / (477313995361328125 * 2 ^ 520)), ((247878477926551329332432048354298871956490520868210187877073052766308313133953404315617874681573316490538743453602504085082664600776815861761466623218688625196500765572799087 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G026082F04AtanPositive : QI := ⟨((2325607408569059440664564465852967623257890902902003874110458316863982481775457890418671675062858611452425348323936728627165026005860083627916730263294082946301823649110091153 : Rat) / (477313995361328125 * 2 ^ 520)), ((2325607408570560699885335663005993164864773923416478218764073159720127023710437686187629956075140028971083703666708808639650333775117952263961999123375059654585893238781188719 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G026082F04AtanValue : QI := ⟨((1560753491069 : Rat) / 1099511627776), ((1560753491071 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_453618ca5c2a3673 : q11EdgeS005G026082F04AtanSeries.lo = N3.frac (-1609332477234219836708898150062630899214375729147359251368250960843645419763361304692524209924011994715290659500122190906175167298771974406743665834521094435487) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G026082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ea29926dec4fe8a2 : q11EdgeS005G026082F04AtanSeries.hi = N3.frac (-1609332477218477992942358454814659751736781475205413052856679919086659580232295075056494977931840438047900561886383455361272014638998851708310911857023428414817) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G026082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082F04AtanSeries_exact : atser q11EdgeS005G026082F04AtanRatio = q11EdgeS005G026082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G026082F04AtanRatio q11EdgeS005G026082F04AtanDown q11EdgeS005G026082F04AtanUp q11EdgeS005G026082F04AtanH0 q11EdgeS005G026082F04AtanP6 q11EdgeS005G026082F04AtanSeries
    q11EdgeS005G026082F04AtanDown_exact q11EdgeS005G026082F04AtanUp_exact q11EdgeS005G026082F04AtanH0_exact q11EdgeS005G026082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G026082F04AtanDown = N3.frac (-103303922847) (1099511627776) := by simp only [q11EdgeS005G026082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G026082F04AtanUp = N3.frac (-51651961423) (549755813888) := by simp only [q11EdgeS005G026082F04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G026082F04AtanH0 = N3.frac (991256291020967920682226467774681210719686271025099617268082232919563062374843783796983263444048930712702026431520846026397) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3537ac07036ea39f
  have hBridge7 : q11EdgeS005G026082F04AtanP6 = N3.frac (1477072334707834278624854024483603882674265447635006270751523303258994180572735696235320638857902441422252833772653262301528697639041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_25fb8fdfcb28144b
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-103303922847 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G026082F04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-103303922847 : Int) * (991256291020967920682226467774681210719686271025099617268082232919563062374843783796983263444048930712702026431520846026397 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-102400663409233448937418738631176999572207019886022022462751195905174026152521910835041107758174306239637818861382384206783082213392259 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G026082F04AtanDown * q11EdgeS005G026082F04AtanH0) = N3.frac (-102400663409233448937418738631176999572207019886022022462751195905174026152521910835041107758174306239637818861382384206783082213392259) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G026082F04AtanDown) = N3.frac (103303922847) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-103303922847) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (103303922847 : Int) * (1477072334707834278624854024483603882674265447635006270751523303258994180572735696235320638857902441422252833772653262301528697639041 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (152587366504096272605523821401891664512291957834884606410076556027589718488707874635616391632883504004937343688977288547279974231059882519069727 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G026082F04AtanDown) * q11EdgeS005G026082F04AtanP6) = N3.frac (152587366504096272605523821401891664512291957834884606410076556027589718488707874635616391632883504004937343688977288547279974231059882519069727) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (152587366504096272605523821401891664512291957834884606410076556027589718488707874635616391632883504004937343688977288547279974231059882519069727 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (152587366504096272605523821401891664512291957834884606410076556027589718488707874635616391632883504004937343688977288547279974231059882519069727 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G026082F04AtanDown) * q11EdgeS005G026082F04AtanP6) / (13 : Rat)) = N3.frac (152587366504096272605523821401891664512291957834884606410076556027589718488707874635616391632883504004937343688977288547279974231059882519069727) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-102400663409233448937418738631176999572207019886022022462751195905174026152521910835041107758174306239637818861382384206783082213392259 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (152587366504096272605523821401891664512291957834884606410076556027589718488707874635616391632883504004937343688977288547279974231059882519069727 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1609332477234219836708898150062630899214375729147359251368250960843645419763361304692524209924011994715290659500122190906175167298771974406743665834521094435487 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G026082F04AtanDown * q11EdgeS005G026082F04AtanH0) - (((-q11EdgeS005G026082F04AtanDown) * q11EdgeS005G026082F04AtanP6) / (13 : Rat))) = N3.frac (-1609332477234219836708898150062630899214375729147359251368250960843645419763361304692524209924011994715290659500122190906175167298771974406743665834521094435487) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-102400663409233448937418738631176999572207019886022022462751195905174026152521910835041107758174306239637818861382384206783082213392259 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (152587366504096272605523821401891664512291957834884606410076556027589718488707874635616391632883504004937343688977288547279974231059882519069727 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1609332477234102344436689995932724645871896272565684786560718099696709660815220060609287904860542570093733339202038389151534654786590568826585749724981410745697 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G026082F04AtanDown * q11EdgeS005G026082F04AtanH0) + (((-q11EdgeS005G026082F04AtanDown) * q11EdgeS005G026082F04AtanP6) / (13 : Rat))) = N3.frac (-1609332477234102344436689995932724645871896272565684786560718099696709660815220060609287904860542570093733339202038389151534654786590568826585749724981410745697) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-51651961423 : Int) * 1099511627776 - (-103303922847 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G026082F04AtanUp - q11EdgeS005G026082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-1609332477234102344436689995932724645871896272565684786560718099696709660815220060609287904860542570093733339202038389151534654786590568826585749724981410745697 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1609332477218477992942358454814659751736781475205413052856679919086659580232295075056494977931840438047900561886383455361272014638998851708310911857023428414817 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G026082F04AtanDown * q11EdgeS005G026082F04AtanH0) + (((-q11EdgeS005G026082F04AtanDown) * q11EdgeS005G026082F04AtanP6) / (13 : Rat))) + (q11EdgeS005G026082F04AtanUp - q11EdgeS005G026082F04AtanDown)) = N3.frac (-1609332477218477992942358454814659751736781475205413052856679919086659580232295075056494977931840438047900561886383455361272014638998851708310911857023428414817) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G026082F04AtanSeries.lo = N3.frac (-1609332477234219836708898150062630899214375729147359251368250960843645419763361304692524209924011994715290659500122190906175167298771974406743665834521094435487) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_453618ca5c2a3673
  have hBridge53 : q11EdgeS005G026082F04AtanSeries.hi = N3.frac (-1609332477218477992942358454814659751736781475205413052856679919086659580232295075056494977931840438047900561886383455361272014638998851708310911857023428414817) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ea29926dec4fe8a2
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-1609332477234219836708898150062630899214375729147359251368250960843645419763361304692524209924011994715290659500122190906175167298771974406743665834521094435487 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-1609332477234219836708898150062630899214375729147359251368250960843645419763361304692524209924011994715290659500122190906175167298771974406743665834521094435487 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G026082F04AtanDown * q11EdgeS005G026082F04AtanH0) - (((-q11EdgeS005G026082F04AtanDown) * q11EdgeS005G026082F04AtanP6) / (13 : Rat))) = q11EdgeS005G026082F04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-1609332477218477992942358454814659751736781475205413052856679919086659580232295075056494977931840438047900561886383455361272014638998851708310911857023428414817 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-1609332477218477992942358454814659751736781475205413052856679919086659580232295075056494977931840438047900561886383455361272014638998851708310911857023428414817 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G026082F04AtanDown * q11EdgeS005G026082F04AtanH0) + (((-q11EdgeS005G026082F04AtanDown) * q11EdgeS005G026082F04AtanP6) / (13 : Rat))) + (q11EdgeS005G026082F04AtanUp - q11EdgeS005G026082F04AtanDown)) = q11EdgeS005G026082F04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_e99b10a572ff870e : q11EdgeS005G026082F04AtanShifted.lo = N3.frac (247878477925050070119852511197533425379315507570046910101880356630386540834655545195320168494794597045475771516875999225867450758548166303416763947643790113028385816194114961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G026082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4cfa9fda3654120c : q11EdgeS005G026082F04AtanShifted.hi = N3.frac (247878477926551329332432048354298871956490520868210187877073052766308313133953404315617874681573316490538743453602504085082664600776815861761466623218688625196500765572799087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G026082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082F04AtanShifted_exact : atanS q11EdgeS005G026082F04AtanReduced = q11EdgeS005G026082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G026082F04AtanReduced q11EdgeS005G026082F04AtanRatio q11EdgeS005G026082F04AtanIndex q11EdgeS005G026082F04AtanSeries q11EdgeS005G026082F04AtanShifted
    q11EdgeS005G026082F04AtanIndex_exact q11EdgeS005G026082F04AtanRatio_exact q11EdgeS005G026082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G026082F04AtanSeries.lo = N3.frac (-1609332477234219836708898150062630899214375729147359251368250960843645419763361304692524209924011994715290659500122190906175167298771974406743665834521094435487) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_453618ca5c2a3673
  have hBridge9 : q11EdgeS005G026082F04AtanSeries.hi = N3.frac (-1609332477218477992942358454814659751736781475205413052856679919086659580232295075056494977931840438047900561886383455361272014638998851708310911857023428414817) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ea29926dec4fe8a2
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-1609332477234219836708898150062630899214375729147359251368250960843645419763361304692524209924011994715290659500122190906175167298771974406743665834521094435487 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (247878477925050070119852511197533425379315507570046910101880356630386540834655545195320168494794597045475771516875999225867450758548166303416763947643790113028385816194114961 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G026082F04AtanSeries.lo) = N3.frac (247878477925050070119852511197533425379315507570046910101880356630386540834655545195320168494794597045475771516875999225867450758548166303416763947643790113028385816194114961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-1609332477218477992942358454814659751736781475205413052856679919086659580232295075056494977931840438047900561886383455361272014638998851708310911857023428414817 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (247878477926551329332432048354298871956490520868210187877073052766308313133953404315617874681573316490538743453602504085082664600776815861761466623218688625196500765572799087 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G026082F04AtanSeries.hi) = N3.frac (247878477926551329332432048354298871956490520868210187877073052766308313133953404315617874681573316490538743453602504085082664600776815861761466623218688625196500765572799087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G026082F04AtanShifted.lo = N3.frac (247878477925050070119852511197533425379315507570046910101880356630386540834655545195320168494794597045475771516875999225867450758548166303416763947643790113028385816194114961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e99b10a572ff870e
  have hBridge21 : q11EdgeS005G026082F04AtanShifted.hi = N3.frac (247878477926551329332432048354298871956490520868210187877073052766308313133953404315617874681573316490538743453602504085082664600776815861761466623218688625196500765572799087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4cfa9fda3654120c
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (247878477925050070119852511197533425379315507570046910101880356630386540834655545195320168494794597045475771516875999225867450758548166303416763947643790113028385816194114961 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (247878477925050070119852511197533425379315507570046910101880356630386540834655545195320168494794597045475771516875999225867450758548166303416763947643790113028385816194114961 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G026082F04AtanSeries.lo) = q11EdgeS005G026082F04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (247878477926551329332432048354298871956490520868210187877073052766308313133953404315617874681573316490538743453602504085082664600776815861761466623218688625196500765572799087 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (247878477926551329332432048354298871956490520868210187877073052766308313133953404315617874681573316490538743453602504085082664600776815861761466623218688625196500765572799087 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G026082F04AtanSeries.hi) = q11EdgeS005G026082F04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G026082F04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_f0578c3a289d71a5 : q11EdgeS005G026082F04AtanPositive.lo = N3.frac (2325607408569059440664564465852967623257890902902003874110458316863982481775457890418671675062858611452425348323936728627165026005860083627916730263294082946301823649110091153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G026082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6978fcf4a206e13b : q11EdgeS005G026082F04AtanPositive.hi = N3.frac (2325607408570560699885335663005993164864773923416478218764073159720127023710437686187629956075140028971083703666708808639650333775117952263961999123375059654585893238781188719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G026082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082F04AtanPositive_exact : atanP q11EdgeS005G026082F04AtanMagnitude = q11EdgeS005G026082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G026082F04AtanMagnitude q11EdgeS005G026082F04AtanReduced q11EdgeS005G026082F04AtanShifted q11EdgeS005G026082F04AtanPositive
    q11EdgeS005G026082F04AtanReduced_exact q11EdgeS005G026082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G026082F04AtanMagnitude = N3.frac (54574518996410652021589) (8320674243725000000000) := by simp only [q11EdgeS005G026082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (8320674243725000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 8320674243725000000000 < (54574518996410652021589 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G026082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G026082F04AtanShifted.lo = N3.frac (247878477925050070119852511197533425379315507570046910101880356630386540834655545195320168494794597045475771516875999225867450758548166303416763947643790113028385816194114961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e99b10a572ff870e
  have hBridge24 : q11EdgeS005G026082F04AtanShifted.hi = N3.frac (247878477926551329332432048354298871956490520868210187877073052766308313133953404315617874681573316490538743453602504085082664600776815861761466623218688625196500765572799087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4cfa9fda3654120c
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (247878477926551329332432048354298871956490520868210187877073052766308313133953404315617874681573316490538743453602504085082664600776815861761466623218688625196500765572799087 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2325607408569059440664564465852967623257890902902003874110458316863982481775457890418671675062858611452425348323936728627165026005860083627916730263294082946301823649110091153 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G026082F04AtanShifted.hi) = N3.frac (2325607408569059440664564465852967623257890902902003874110458316863982481775457890418671675062858611452425348323936728627165026005860083627916730263294082946301823649110091153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (247878477925050070119852511197533425379315507570046910101880356630386540834655545195320168494794597045475771516875999225867450758548166303416763947643790113028385816194114961 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2325607408570560699885335663005993164864773923416478218764073159720127023710437686187629956075140028971083703666708808639650333775117952263961999123375059654585893238781188719 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G026082F04AtanShifted.lo) = N3.frac (2325607408570560699885335663005993164864773923416478218764073159720127023710437686187629956075140028971083703666708808639650333775117952263961999123375059654585893238781188719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G026082F04AtanPositive.lo = N3.frac (2325607408569059440664564465852967623257890902902003874110458316863982481775457890418671675062858611452425348323936728627165026005860083627916730263294082946301823649110091153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f0578c3a289d71a5
  have hBridge46 : q11EdgeS005G026082F04AtanPositive.hi = N3.frac (2325607408570560699885335663005993164864773923416478218764073159720127023710437686187629956075140028971083703666708808639650333775117952263961999123375059654585893238781188719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6978fcf4a206e13b
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2325607408569059440664564465852967623257890902902003874110458316863982481775457890418671675062858611452425348323936728627165026005860083627916730263294082946301823649110091153 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2325607408569059440664564465852967623257890902902003874110458316863982481775457890418671675062858611452425348323936728627165026005860083627916730263294082946301823649110091153 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G026082F04AtanShifted.hi) = q11EdgeS005G026082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2325607408570560699885335663005993164864773923416478218764073159720127023710437686187629956075140028971083703666708808639650333775117952263961999123375059654585893238781188719 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2325607408570560699885335663005993164864773923416478218764073159720127023710437686187629956075140028971083703666708808639650333775117952263961999123375059654585893238781188719 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G026082F04AtanShifted.lo) = q11EdgeS005G026082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G026082F04AtanValue_exact : atanI q11EdgeS005G026082F04AtanArgument = q11EdgeS005G026082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G026082F04AtanArgument q11EdgeS005G026082F04AtanMagnitude q11EdgeS005G026082F04AtanPositive q11EdgeS005G026082F04AtanValue
    q11EdgeS005G026082F04AtanMagnitude_exact q11EdgeS005G026082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G026082F04AtanArgument = N3.frac (54574518996410652021589) (8320674243725000000000) := by simp only [q11EdgeS005G026082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (8320674243725000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 8320674243725000000000 ≤ (54574518996410652021589 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G026082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G026082F04AtanPositive.lo = N3.frac (2325607408569059440664564465852967623257890902902003874110458316863982481775457890418671675062858611452425348323936728627165026005860083627916730263294082946301823649110091153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f0578c3a289d71a5
  have hBridge10 : q11EdgeS005G026082F04AtanPositive.hi = N3.frac (2325607408570560699885335663005993164864773923416478218764073159720127023710437686187629956075140028971083703666708808639650333775117952263961999123375059654585893238781188719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6978fcf4a206e13b
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1560753491069 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2325607408569059440664564465852967623257890902902003874110458316863982481775457890418671675062858611452425348323936728627165026005860083627916730263294082946301823649110091153 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1048676244301856939975945657049206903801415780497829020537317777355657373445579682631542880534540701897582739291587254730447857058563374371116708978366647830328577462766665728 rfl
  have hInt13 : (2325607408569059440664564465852967623257890902902003874110458316863982481775457890418671675062858611452425348323936728627165026005860083627916730263294082946301823649110091153 : Int) * 1099511627776 < ((1560753491069 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 589655754950162065965655786213006471883013563546724906599069552376457591654959932087533800674574328756436046114256560809665379842652264852074219080116040169671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS005G026082F04AtanPositive.lo) = N3.frac (1560753491069) 1099511627776 := root129_rdn_cert (1560753491069 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1560753491071 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2325607408570560699885335663005993164864773923416478218764073159720127023710437686187629956075140028971083703666708808639650333775117952263961999123375059654585893238781188719 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1060996214593706265813674429274958099602274095540173844714860754091070407944397235560840622662156805797920084578778587851393175671858206719124468617243618179257458715938258943 rfl
  have hInt17 : (2325607408570560699885335663005993164864773923416478218764073159720127023710437686187629956075140028971083703666708808639650333775117952263961999123375059654585893238781188719 : Int) * 1099511627776 ≤ (1560753491071 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 577335784658312740127927013987255276082155248504380082421526575641044557156142379158236058546958224856098700827065227688720061229357432504066459441239069820742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS005G026082F04AtanPositive.hi) = N3.frac (1560753491071) 1099511627776 := root129_rup_cert (1560753491071 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G026082F04AtanValue.lo = N3.frac (1560753491069) (1099511627776) := by simp only [q11EdgeS005G026082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G026082F04AtanValue.hi = N3.frac (1560753491071) (1099511627776) := by simp only [q11EdgeS005G026082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1560753491069 : Int) * 1099511627776 = (1560753491069 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G026082F04AtanPositive.lo) = q11EdgeS005G026082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1560753491071 : Int) * 1099511627776 = (1560753491071 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G026082F04AtanPositive.hi) = q11EdgeS005G026082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G026082F04 : EV := ⟨⟨((3852696072515 : Rat) / 1099511627776), ((3852696076553 : Rat) / 1099511627776)⟩, ⟨((3390809413313 : Rat) / 2199023255552), ((847702353765 : Rat) / 549755813888)⟩, ⟨((1560753491069 : Rat) / 1099511627776), ((1560753491071 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G026082F04AtU_exact : edge q11EdgeS005G026082F04U q11EdgeS005G026082Y = q11EdgeS005G026082F04 := by
  refine q11Edge082_exact q11EdgeS005G026082F04U q11EdgeS005G026082Y q11EdgeS005G026082F04LogArgument q11EdgeS005G026082F04AtanArgument q11EdgeS005G026082F04LogValue q11EdgeS005G026082F04AtanValue q11EdgeS005G026082F04
    q11EdgeS005G026082F04LogArgument_exact q11EdgeS005G026082F04AtanArgument_exact q11EdgeS005G026082F04LogValue_exact q11EdgeS005G026082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G026082F04U = N3.frac (54574518996410652021589) (11811754332707400805000) := by simp only [q11EdgeS005G026082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 11811754332707400805000 ≤ (54574518996410652021589 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G026082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (2362350866541480161 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 2362350866541480161 ≤ (1664134848745000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G026082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G026082F04LogValue.lo = N3.frac (3390809413313) (1099511627776) := by simp only [q11EdgeS005G026082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G026082F04LogValue.hi = N3.frac (847702353765) (274877906944) := by simp only [q11EdgeS005G026082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (3390809413313 : Int) * (2199023255552 : Int) = (3390809413313 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082F04LogValue.lo) = N3.frac (3390809413313) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (847702353765 : Int) * (549755813888 : Int) = (847702353765 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082F04LogValue.hi) = N3.frac (847702353765) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G026082F04AtanValue.lo = N3.frac (1560753491069) (1099511627776) := by simp only [q11EdgeS005G026082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G026082F04AtanValue.hi = N3.frac (1560753491071) (1099511627776) := by simp only [q11EdgeS005G026082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((3390809413313 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1191786157761 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082F04LogValue.lo) - (1 : Rat)) = N3.frac (1191786157761) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (25974322466490669872455205519360000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (54574518996410652021589 : Int) * (1191786157761 : Int) * (25974322466490669872455205519360000 : Int) = (65041156306386956722942341531902229 : Int) * 11811754332707400805000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G026082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082F04LogValue.lo) - (1 : Rat))) = N3.frac (65041156306386956722942341531902229) (25974322466490669872455205519360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (40584878853891671675711258624 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (1664134848745000000 : Int) * (1560753491069 : Int) * (40584878853891671675711258624 : Int) = (40582879293567828489975078125 : Int) * 2362350866541480161 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G026082Y * q11EdgeS005G026082F04AtanValue.lo) = N3.frac (40582879293567828489975078125) (40584878853891671675711258624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (25974322466490669872455205519360000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (40584878853891671675711258624 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (25974322466490669872455205519360000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((65041156306386956722942341531902229 : Int) * 40584878853891671675711258624 + (40582879293567828489975078125 : Int) * 25974322466490669872455205519360000) * (25974322466490669872455205519360000 : Int) = (91014199054270366956526391531902229 : Int) * 25974322466490669872455205519360000 * 40584878853891671675711258624 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G026082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G026082Y * q11EdgeS005G026082F04AtanValue.lo)) = N3.frac (91014199054270366956526391531902229) (25974322466490669872455205519360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((847702353765 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (297946539877 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082F04LogValue.hi) - (1 : Rat)) = N3.frac (297946539877) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (6493580616622667468113801379840000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (54574518996410652021589 : Int) * (297946539877 : Int) * (6493580616622667468113801379840000 : Int) = (16260289100432160352417937653404553 : Int) * 11811754332707400805000 * 549755813888 := by decide +kernel
  have hBridge67 : (q11EdgeS005G026082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082F04LogValue.hi) - (1 : Rat))) = N3.frac (16260289100432160352417937653404553) (6493580616622667468113801379840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (40584878853891671675711258624 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (1664134848745000000 : Int) * (1560753491071 : Int) * (40584878853891671675711258624 : Int) = (40582879293619832703998359375 : Int) * 2362350866541480161 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G026082Y * q11EdgeS005G026082F04AtanValue.hi) = N3.frac (40582879293619832703998359375) (40584878853891671675711258624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (6493580616622667468113801379840000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (40584878853891671675711258624 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (6493580616622667468113801379840000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((16260289100432160352417937653404553 : Int) * 40584878853891671675711258624 + (40582879293619832703998359375 : Int) * 6493580616622667468113801379840000) * (6493580616622667468113801379840000 : Int) = (22753549787411333585057675153404553 : Int) * 6493580616622667468113801379840000 * 40584878853891671675711258624 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G026082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G026082Y * q11EdgeS005G026082F04AtanValue.hi)) = N3.frac (22753549787411333585057675153404553) (6493580616622667468113801379840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (25974322466490669872455205519360000 : Nat) := by decide +kernel
  have hInt79 : (3852696072515 : Int) * 25974322466490669872455205519360000 ≤ (91014199054270366956526391531902229 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (91014199054270366956526391531902229 : Int) * 1099511627776 < ((3852696072515 : Int)+1) * 25974322466490669872455205519360000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G026082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G026082Y * q11EdgeS005G026082F04AtanValue.lo))) = N3.frac (3852696072515) 1099511627776 := root129_rdn_cert (3852696072515 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (6493580616622667468113801379840000 : Nat) := by decide +kernel
  have hInt83 : ((3852696076553 : Int)-1) * 6493580616622667468113801379840000 < (22753549787411333585057675153404553 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (22753549787411333585057675153404553 : Int) * 1099511627776 ≤ (3852696076553 : Int) * 6493580616622667468113801379840000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G026082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G026082Y * q11EdgeS005G026082F04AtanValue.hi))) = N3.frac (3852696076553) 1099511627776 := root129_rup_cert (3852696076553 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G026082F04.g.lo = N3.frac (3852696072515) (1099511627776) := by simp only [q11EdgeS005G026082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (3852696072515 : Int) * 1099511627776 = (3852696072515 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G026082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G026082Y * q11EdgeS005G026082F04AtanValue.lo))) = q11EdgeS005G026082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G026082F04.g.hi = N3.frac (3852696076553) (1099511627776) := by simp only [q11EdgeS005G026082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (3852696076553 : Int) * 1099511627776 = (3852696076553 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G026082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G026082Y * q11EdgeS005G026082F04AtanValue.hi))) = q11EdgeS005G026082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G026082F04.l.lo = N3.frac (3390809413313) (2199023255552) := by simp only [q11EdgeS005G026082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (3390809413313 : Int) * 2199023255552 = (3390809413313 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082F04LogValue.lo) = q11EdgeS005G026082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G026082F04.l.hi = N3.frac (847702353765) (549755813888) := by simp only [q11EdgeS005G026082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (847702353765 : Int) * 549755813888 = (847702353765 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082F04LogValue.hi) = q11EdgeS005G026082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G026082F04.a.lo = N3.frac (1560753491069) (1099511627776) := by simp only [q11EdgeS005G026082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1560753491069 : Int) * 1099511627776 = (1560753491069 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G026082F04AtanValue.lo = q11EdgeS005G026082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G026082F04.a.hi = N3.frac (1560753491071) (1099511627776) := by simp only [q11EdgeS005G026082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (1560753491071 : Int) * 1099511627776 = (1560753491071 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G026082F04AtanValue.hi = q11EdgeS005G026082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G026082F04_exact : edge (q11EdgeS005G026082X + frequencyEdge 4) q11EdgeS005G026082Y = q11EdgeS005G026082F04 := by
  rw [q11EdgeS005G026082F04U_exact]
  exact q11EdgeS005G026082F04AtU_exact

end Li2Lean.P0.Q11Data
end
