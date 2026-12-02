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

def q11EdgeS005G026082P01U : Rat := ((-1503891687768963451393 : Rat) / 5905877166353700402500)
def q11EdgeS005G026082P01LogArgument : Rat := ((19570095176087731629373733579560234673640449 : Rat) / 34879385104058013817584622604728662006250000)
def q11EdgeS005G026082P01AtanArgument : Rat := ((-1503891687768963451393 : Rat) / 4160337121862500000000)
theorem q11EdgeS005G026082P01U_exact : q11EdgeS005G026082X - pinnedEdge 1 = q11EdgeS005G026082P01U := by
  have hBridge1 : q11EdgeS005G026082X = N3.frac (1421624499227348399089) (11811754332707400805000) := by simp only [q11EdgeS005G026082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (5905877166353700402500 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1421624499227348399089 : Int) * 32 - (12 : Int) * 11811754332707400805000) * (5905877166353700402500 : Int) = (-1503891687768963451393 : Int) * 11811754332707400805000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G026082X - pinnedEdge 1) = N3.frac (-1503891687768963451393) (5905877166353700402500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G026082P01U = N3.frac (-1503891687768963451393) (5905877166353700402500) := by simp only [q11EdgeS005G026082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (5905877166353700402500 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (5905877166353700402500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-1503891687768963451393 : Int) * 5905877166353700402500 = (-1503891687768963451393 : Int) * 5905877166353700402500 := by decide +kernel
  have hBridge12 : (q11EdgeS005G026082X - pinnedEdge 1) = q11EdgeS005G026082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G026082P01LogArgument_exact : q11EdgeS005G026082P01U ^ 2 + q11EdgeS005G026082Y ^ 2 = q11EdgeS005G026082P01LogArgument := by
  have hBridge1 : q11EdgeS005G026082P01U = N3.frac (-1503891687768963451393) (5905877166353700402500) := by simp only [q11EdgeS005G026082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (5905877166353700402500 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (5905877166353700402500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (34879385104058013817584622604728662006250000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-1503891687768963451393 : Int) * (-1503891687768963451393 : Int) * (34879385104058013817584622604728662006250000 : Int) = (2261690208540581453904827329560234673640449 : Int) * 5905877166353700402500 * 5905877166353700402500 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082P01U * q11EdgeS005G026082P01U) = N3.frac (2261690208540581453904827329560234673640449) (34879385104058013817584622604728662006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P01U ^ 2) = (q11EdgeS005G026082P01U * q11EdgeS005G026082P01U) := pow_two q11EdgeS005G026082P01U
  have hBridge8 : (q11EdgeS005G026082P01U ^ 2) = N3.frac (2261690208540581453904827329560234673640449) (34879385104058013817584622604728662006250000) := hBridge7.trans hBridge6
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
  have hInt20 : ((2261690208540581453904827329560234673640449 : Int) * 5580701616649282210813539616756585921 + (2769344794807544028075025000000000000 : Int) * 34879385104058013817584622604728662006250000) * (34879385104058013817584622604728662006250000 : Int) = (19570095176087731629373733579560234673640449 : Int) * 34879385104058013817584622604728662006250000 * 5580701616649282210813539616756585921 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G026082P01U ^ 2) + (q11EdgeS005G026082Y ^ 2)) = N3.frac (19570095176087731629373733579560234673640449) (34879385104058013817584622604728662006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G026082P01LogArgument = N3.frac (19570095176087731629373733579560234673640449) (34879385104058013817584622604728662006250000) := by simp only [q11EdgeS005G026082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (34879385104058013817584622604728662006250000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (34879385104058013817584622604728662006250000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (19570095176087731629373733579560234673640449 : Int) * 34879385104058013817584622604728662006250000 = (19570095176087731629373733579560234673640449 : Int) * 34879385104058013817584622604728662006250000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G026082P01U ^ 2) + (q11EdgeS005G026082Y ^ 2)) = q11EdgeS005G026082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G026082P01AtanArgument_exact : q11EdgeS005G026082P01U / q11EdgeS005G026082Y = q11EdgeS005G026082P01AtanArgument := by
  have hBridge1 : q11EdgeS005G026082P01U = N3.frac (-1503891687768963451393) (5905877166353700402500) := by simp only [q11EdgeS005G026082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082Y = N3.frac (1664134848745000000) (2362350866541480161) := by simp only [q11EdgeS005G026082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5905877166353700402500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4160337121862500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1664134848745000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-1503891687768963451393 : Int) * 2362350866541480161 * (4160337121862500000000 : Int) = (-1503891687768963451393 : Int) * 5905877166353700402500 * (1664134848745000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082P01U / q11EdgeS005G026082Y) = N3.frac (-1503891687768963451393) (4160337121862500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G026082P01AtanArgument = N3.frac (-1503891687768963451393) (4160337121862500000000) := by simp only [q11EdgeS005G026082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (4160337121862500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4160337121862500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-1503891687768963451393 : Int) * 4160337121862500000000 = (-1503891687768963451393 : Int) * 4160337121862500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G026082P01U / q11EdgeS005G026082Y) = q11EdgeS005G026082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G026082P01LogK : Int := -1
def q11EdgeS005G026082P01LogDown : Rat := ((1233826063079 : Rat) / 1099511627776)
def q11EdgeS005G026082P01LogUp : Rat := ((154228257885 : Rat) / 137438953472)
def q11EdgeS005G026082P01LogY : Rat := ((134314435303 : Rat) / 2333337690855)
theorem q11EdgeS005G026082P01LogK_exact : logRed q11EdgeS005G026082P01LogArgument = q11EdgeS005G026082P01LogK := by
  have hBridge1 : q11EdgeS005G026082P01LogArgument = N3.frac (19570095176087731629373733579560234673640449) (34879385104058013817584622604728662006250000) := by simp only [q11EdgeS005G026082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (34879385104058013817584622604728662006250000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (6088446275258768907800511215568953346532049 : Int) * 19570095176087731629373733579560234673640449 + (-3416100161337086450224419493550628280723533 : Int) * 34879385104058013817584622604728662006250000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G026082P01LogArgument.num = (19570095176087731629373733579560234673640449 : Int) ∧ q11EdgeS005G026082P01LogArgument.den = (34879385104058013817584622604728662006250000 : Nat) := N3.canonical hInt2 (6088446275258768907800511215568953346532049) (-3416100161337086450224419493550628280723533) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 19570095176087731629373733579560234673640449 := by decide +kernel
  have hInt6 : (19570095176087731629373733579560234673640449 : Nat) < 2 ^ (143 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 19570095176087731629373733579560234673640449 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 34879385104058013817584622604728662006250000 := by decide +kernel
  have hInt9 : (34879385104058013817584622604728662006250000 : Nat) < 2 ^ (144 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 34879385104058013817584622604728662006250000 = 144 := N3.log2 hInt8 hInt9
  have hInt11 : (-1 : Int) < 0 := by decide +kernel
  have hInt12 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge13 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge13]
  have hBridge16 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge15
  have hBridge17 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge16.trans hBridge14
  have hInt18 : (34879385104058013817584622604728662006250000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (17439692552029006908792311302364331003125000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (19570095176087731629373733579560234673640449 : Int) * 2 * (17439692552029006908792311302364331003125000 : Int) = (19570095176087731629373733579560234673640449 : Int) * 34879385104058013817584622604728662006250000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G026082P01LogArgument / pow2z (-1 : Int)) = N3.frac (19570095176087731629373733579560234673640449) (17439692552029006908792311302364331003125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (17439692552029006908792311302364331003125000 : Int) := by decide +kernel
  have hInt41 : 0 < (3 : Int) := by decide +kernel
  have hInt42 : (19570095176087731629373733579560234673640449 : Int) * 3 ≤ (4 : Int) * 17439692552029006908792311302364331003125000 := by decide +kernel
  have hBridge43 : (q11EdgeS005G026082P01LogArgument / pow2z (-1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : 0 < (17439692552029006908792311302364331003125000 : Int) := by decide +kernel
  have hInt46 : (2 : Int) * 17439692552029006908792311302364331003125000 ≤ (19570095176087731629373733579560234673640449 : Int) * 3 := by decide +kernel
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G026082P01LogArgument / pow2z (-1 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (143 : Int) - 144 = -1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G026082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G026082P01LogArgument.den : Int) = -1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 19570095176087731629373733579560234673640449 : Int) - (Nat.log2 34879385104058013817584622604728662006250000 : Int)) = -1
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS005G026082P01LogArgument (-1) he hBridge43 hBridge47
theorem q11EdgeS005G026082P01LogDown_exact : rdn (q11EdgeS005G026082P01LogArgument / pow2z q11EdgeS005G026082P01LogK) = q11EdgeS005G026082P01LogDown := by
  have hInt1 : (-1 : Int) < 0 := by decide +kernel
  have hInt2 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge3 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge3]
  have hBridge6 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge5
  have hBridge7 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS005G026082P01LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G026082P01LogK]
  have hBridge9 : pow2z q11EdgeS005G026082P01LogK = N3.frac (1) (2) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G026082P01LogArgument = N3.frac (19570095176087731629373733579560234673640449) (34879385104058013817584622604728662006250000) := by simp only [q11EdgeS005G026082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (34879385104058013817584622604728662006250000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (17439692552029006908792311302364331003125000 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (19570095176087731629373733579560234673640449 : Int) * 2 * (17439692552029006908792311302364331003125000 : Int) = (19570095176087731629373733579560234673640449 : Int) * 34879385104058013817584622604728662006250000 * (1 : Int) := by decide +kernel
  have hBridge16 : (q11EdgeS005G026082P01LogArgument / pow2z q11EdgeS005G026082P01LogK) = N3.frac (19570095176087731629373733579560234673640449) (17439692552029006908792311302364331003125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (17439692552029006908792311302364331003125000 : Nat) := by decide +kernel
  have hInt18 : (1233826063079 : Int) * 17439692552029006908792311302364331003125000 ≤ (19570095176087731629373733579560234673640449 : Int) * 1099511627776 := by decide +kernel
  have hInt19 : (19570095176087731629373733579560234673640449 : Int) * 1099511627776 < ((1233826063079 : Int)+1) * 17439692552029006908792311302364331003125000 := by decide +kernel
  have hBridge20 : (rdn (q11EdgeS005G026082P01LogArgument / pow2z q11EdgeS005G026082P01LogK)) = N3.frac (1233826063079) 1099511627776 := root129_rdn_cert (1233826063079 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G026082P01LogDown = N3.frac (1233826063079) (1099511627776) := by simp only [q11EdgeS005G026082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1233826063079 : Int) * 1099511627776 = (1233826063079 : Int) * 1099511627776 := by decide +kernel
  have hBridge25 : (rdn (q11EdgeS005G026082P01LogArgument / pow2z q11EdgeS005G026082P01LogK)) = q11EdgeS005G026082P01LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS005G026082P01LogUp_exact : rup (q11EdgeS005G026082P01LogArgument / pow2z q11EdgeS005G026082P01LogK) = q11EdgeS005G026082P01LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := by decide +kernel
  have hBridge8 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-1 : Int) < 0 := by decide +kernel
  have hInt10 : (-(-1 : Int)).toNat = 1 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 1 = 2 := by decide +kernel
  have hBridge12 : (2 : Rat) ^ 1 = 2 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-1 : Int) = ((1 : Rat) / (2 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS005G026082P01LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G026082P01LogK]
  have hBridge16 : pow2z q11EdgeS005G026082P01LogK = N3.frac (1) (2) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS005G026082P01LogArgument = N3.frac (19570095176087731629373733579560234673640449) (34879385104058013817584622604728662006250000) := by simp only [q11EdgeS005G026082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (34879385104058013817584622604728662006250000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (17439692552029006908792311302364331003125000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (19570095176087731629373733579560234673640449 : Int) * 2 * (17439692552029006908792311302364331003125000 : Int) = (19570095176087731629373733579560234673640449 : Int) * 34879385104058013817584622604728662006250000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G026082P01LogArgument / pow2z q11EdgeS005G026082P01LogK) = N3.frac (19570095176087731629373733579560234673640449) (17439692552029006908792311302364331003125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (17439692552029006908792311302364331003125000 : Nat) := by decide +kernel
  have hInt25 : ((1233826063080 : Int)-1) * 17439692552029006908792311302364331003125000 < (19570095176087731629373733579560234673640449 : Int) * 1099511627776 := by decide +kernel
  have hInt26 : (19570095176087731629373733579560234673640449 : Int) * 1099511627776 ≤ (1233826063080 : Int) * 17439692552029006908792311302364331003125000 := by decide +kernel
  have hBridge27 : (rup (q11EdgeS005G026082P01LogArgument / pow2z q11EdgeS005G026082P01LogK)) = N3.frac (1233826063080) 1099511627776 := root129_rup_cert (1233826063080 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS005G026082P01LogUp = N3.frac (154228257885) (137438953472) := by simp only [q11EdgeS005G026082P01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt29 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1233826063080 : Int) * 137438953472 = (154228257885 : Int) * 1099511627776 := by decide +kernel
  have hBridge32 : (rup (q11EdgeS005G026082P01LogArgument / pow2z q11EdgeS005G026082P01LogK)) = q11EdgeS005G026082P01LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS005G026082P01LogY_exact : logCoordinate q11EdgeS005G026082P01LogDown = q11EdgeS005G026082P01LogY := by
  have hBridge1 : q11EdgeS005G026082P01LogDown = N3.frac (1233826063079) (1099511627776) := by simp only [q11EdgeS005G026082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1233826063079 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (134314435303 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G026082P01LogDown - (1 : Rat)) = N3.frac (134314435303) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1233826063079 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2333337690855 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G026082P01LogDown + (1 : Rat)) = N3.frac (2333337690855) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2333337690855 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2333337690855 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (134314435303 : Int) * 1099511627776 * (2333337690855 : Int) = (134314435303 : Int) * 1099511627776 * (2333337690855 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G026082P01LogDown - (1 : Rat)) / (q11EdgeS005G026082P01LogDown + (1 : Rat))) = N3.frac (134314435303) (2333337690855) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G026082P01LogDown = ((q11EdgeS005G026082P01LogDown - (1 : Rat)) / (q11EdgeS005G026082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G026082P01LogDown = N3.frac (134314435303) (2333337690855) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G026082P01LogY = N3.frac (134314435303) (2333337690855) := by simp only [q11EdgeS005G026082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2333337690855 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2333337690855 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (134314435303 : Int) * 2333337690855 = (134314435303 : Int) * 2333337690855 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G026082P01LogDown = q11EdgeS005G026082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G026082P01LogH0 : Rat := ((122920921068752090419247733729056722187018951371451346419761573527160988194588263009857272226317383429104719071755133716077556 : Rat) / 122785033733450008639484331927033671584600146076148988335255189720983757550707100980381577227284039976955790094404132412109375)
def q11EdgeS005G026082P01LogH1 : Rat := ((7532403930815523427534411089796911085293804788113465489735339326098607615657611085816456310413919109 : Rat) / 22552268901493479691596615821641609686364116787179826937267469269049155668521403565364149700155859375)
def q11EdgeS005G026082P01LogH2 : Rat := ((830413439498033878797695316355996178539990173383606034540623866944433436576 : Rat) / 4142238000352578999266001843221410147811616443411184737970534616836375609375)
def q11EdgeS005G026082P01LogH3 : Rat := ((108968923397252509048999968343238628613228361679389 : Rat) / 760816382888582374111787442102331556983676108799375)
def q11EdgeS005G026082P01LogH4 : Rat := ((2224128736406920481898428 : Rat) / 19963037525069993018980425)
def q11EdgeS005G026082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G026082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G026082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G026082P01LogP1 : Rat := ((18040367530763772701809 : Rat) / 5444464779564543550631025)
def q11EdgeS005G026082P01LogP2 : Rat := ((325454860645035781400614260463568619631872481 : Rat) / 29642196735918793796563147094896034687675692550625)
def q11EdgeS005G026082P01LogP3 : Rat := ((5871325300709951904699549989785752737460227112763045813783126018129 : Rat) / 161385896117632948023350721164470525239413627665370833946903946110508140625)
def q11EdgeS005G026082P01LogP4 : Rat := ((105920866317479660277526195393449546321571218592860915789469319887757788201810310245095361 : Rat) / 878659827330914793179088928115906870897303251448564685867563737755161909163171567481720118187890625)
def q11EdgeS005G026082P01LogP5 : Rat := ((1910851357544230200951365708593992407171331760259732102177088551245769857461542270682723336738837326861822208049 : Rat) / 4783832483121428908031857088066246944854551145823986558516435963155211333144432505729152359504572986115160653028732431640625)
def q11EdgeS005G026082P01LogP6 : Rat := ((34472460786756807160195345214274182164861499986098695068316458053095253760164358600562687974467981415389091654878677448024582836660641 : Rat) / 26045407465691413445577280575412810500257343295714633767109042277698222423681644308048693555864590045792174455813500071526886108082861644394775390625)
theorem q11EdgeS005G026082P01LogH6_exact : hsum (q11EdgeS005G026082P01LogY ^ 2) 6 0 = q11EdgeS005G026082P01LogH6 := by
  have hBridge1 : q11EdgeS005G026082P01LogY = N3.frac (134314435303) (2333337690855) := by simp only [q11EdgeS005G026082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2333337690855 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2333337690855 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5444464779564543550631025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (134314435303 : Int) * (134314435303 : Int) * (5444464779564543550631025 : Int) = (18040367530763772701809 : Int) * 2333337690855 * 2333337690855 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082P01LogY * q11EdgeS005G026082P01LogY) = N3.frac (18040367530763772701809) (5444464779564543550631025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P01LogY ^ 2) = (q11EdgeS005G026082P01LogY * q11EdgeS005G026082P01LogY) := pow_two q11EdgeS005G026082P01LogY
  have hBridge8 : (q11EdgeS005G026082P01LogY ^ 2) = N3.frac (18040367530763772701809) (5444464779564543550631025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082P01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G026082P01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G026082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G026082P01LogH5_exact : hsum (q11EdgeS005G026082P01LogY ^ 2) 5 1 = q11EdgeS005G026082P01LogH5 := by
  have hBridge1 : q11EdgeS005G026082P01LogY = N3.frac (134314435303) (2333337690855) := by simp only [q11EdgeS005G026082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2333337690855 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2333337690855 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5444464779564543550631025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (134314435303 : Int) * (134314435303 : Int) * (5444464779564543550631025 : Int) = (18040367530763772701809 : Int) * 2333337690855 * 2333337690855 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082P01LogY * q11EdgeS005G026082P01LogY) = N3.frac (18040367530763772701809) (5444464779564543550631025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P01LogY ^ 2) = (q11EdgeS005G026082P01LogY * q11EdgeS005G026082P01LogY) := pow_two q11EdgeS005G026082P01LogY
  have hBridge8 : (q11EdgeS005G026082P01LogY ^ 2) = N3.frac (18040367530763772701809) (5444464779564543550631025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082P01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G026082P01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G026082P01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G026082P01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5444464779564543550631025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (18040367530763772701809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5444464779564543550631025 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G026082P01LogY ^ 2) * q11EdgeS005G026082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G026082P01LogY ^ 2) * q11EdgeS005G026082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G026082P01LogY ^ 2) * q11EdgeS005G026082P01LogH6)) = q11EdgeS005G026082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G026082P01LogY ^ 2) 5 0 q11EdgeS005G026082P01LogH6 q11EdgeS005G026082P01LogH5 q11EdgeS005G026082P01LogH6_exact hBridge32
theorem q11EdgeS005G026082P01LogH4_exact : hsum (q11EdgeS005G026082P01LogY ^ 2) 4 2 = q11EdgeS005G026082P01LogH4 := by
  have hBridge1 : q11EdgeS005G026082P01LogY = N3.frac (134314435303) (2333337690855) := by simp only [q11EdgeS005G026082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2333337690855 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2333337690855 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5444464779564543550631025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (134314435303 : Int) * (134314435303 : Int) * (5444464779564543550631025 : Int) = (18040367530763772701809 : Int) * 2333337690855 * 2333337690855 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082P01LogY * q11EdgeS005G026082P01LogY) = N3.frac (18040367530763772701809) (5444464779564543550631025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P01LogY ^ 2) = (q11EdgeS005G026082P01LogY * q11EdgeS005G026082P01LogY) := pow_two q11EdgeS005G026082P01LogY
  have hBridge8 : (q11EdgeS005G026082P01LogY ^ 2) = N3.frac (18040367530763772701809) (5444464779564543550631025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082P01LogH4 = N3.frac (2224128736406920481898428) (19963037525069993018980425) := by simp only [q11EdgeS005G026082P01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G026082P01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G026082P01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5444464779564543550631025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (59889112575209979056941275 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (18040367530763772701809 : Int) * (1 : Int) * (59889112575209979056941275 : Int) = (18040367530763772701809 : Int) * 5444464779564543550631025 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G026082P01LogY ^ 2) * q11EdgeS005G026082P01LogH5) = N3.frac (18040367530763772701809) (59889112575209979056941275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (59889112575209979056941275 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (19963037525069993018980425 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 59889112575209979056941275 + (18040367530763772701809 : Int) * 9) * (19963037525069993018980425 : Int) = (2224128736406920481898428 : Int) * 9 * 59889112575209979056941275 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G026082P01LogY ^ 2) * q11EdgeS005G026082P01LogH5)) = N3.frac (2224128736406920481898428) (19963037525069993018980425) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19963037525069993018980425 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (19963037525069993018980425 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2224128736406920481898428 : Int) * 19963037525069993018980425 = (2224128736406920481898428 : Int) * 19963037525069993018980425 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G026082P01LogY ^ 2) * q11EdgeS005G026082P01LogH5)) = q11EdgeS005G026082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G026082P01LogY ^ 2) 4 1 q11EdgeS005G026082P01LogH5 q11EdgeS005G026082P01LogH4 q11EdgeS005G026082P01LogH5_exact hBridge32
theorem q11EdgeS005G026082P01LogH3_exact : hsum (q11EdgeS005G026082P01LogY ^ 2) 3 3 = q11EdgeS005G026082P01LogH3 := by
  have hBridge1 : q11EdgeS005G026082P01LogY = N3.frac (134314435303) (2333337690855) := by simp only [q11EdgeS005G026082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2333337690855 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2333337690855 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5444464779564543550631025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (134314435303 : Int) * (134314435303 : Int) * (5444464779564543550631025 : Int) = (18040367530763772701809 : Int) * 2333337690855 * 2333337690855 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082P01LogY * q11EdgeS005G026082P01LogY) = N3.frac (18040367530763772701809) (5444464779564543550631025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P01LogY ^ 2) = (q11EdgeS005G026082P01LogY * q11EdgeS005G026082P01LogY) := pow_two q11EdgeS005G026082P01LogY
  have hBridge8 : (q11EdgeS005G026082P01LogY ^ 2) = N3.frac (18040367530763772701809) (5444464779564543550631025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082P01LogH3 = N3.frac (108968923397252509048999968343238628613228361679389) (760816382888582374111787442102331556983676108799375) := by simp only [q11EdgeS005G026082P01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G026082P01LogH4 = N3.frac (2224128736406920481898428) (19963037525069993018980425) := by simp only [q11EdgeS005G026082P01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5444464779564543550631025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (19963037525069993018980425 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (108688054698368910587398206014618793854810872685625 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (18040367530763772701809 : Int) * (2224128736406920481898428 : Int) * (108688054698368910587398206014618793854810872685625 : Int) = (40124099840514065943108904088547822631069856252 : Int) * 5444464779564543550631025 * 19963037525069993018980425 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G026082P01LogY ^ 2) * q11EdgeS005G026082P01LogH4) = N3.frac (40124099840514065943108904088547822631069856252) (108688054698368910587398206014618793854810872685625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (108688054698368910587398206014618793854810872685625 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (760816382888582374111787442102331556983676108799375 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 108688054698368910587398206014618793854810872685625 + (40124099840514065943108904088547822631069856252 : Int) * 7) * (760816382888582374111787442102331556983676108799375 : Int) = (108968923397252509048999968343238628613228361679389 : Int) * 7 * 108688054698368910587398206014618793854810872685625 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G026082P01LogY ^ 2) * q11EdgeS005G026082P01LogH4)) = N3.frac (108968923397252509048999968343238628613228361679389) (760816382888582374111787442102331556983676108799375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (760816382888582374111787442102331556983676108799375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (760816382888582374111787442102331556983676108799375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (108968923397252509048999968343238628613228361679389 : Int) * 760816382888582374111787442102331556983676108799375 = (108968923397252509048999968343238628613228361679389 : Int) * 760816382888582374111787442102331556983676108799375 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G026082P01LogY ^ 2) * q11EdgeS005G026082P01LogH4)) = q11EdgeS005G026082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G026082P01LogY ^ 2) 3 2 q11EdgeS005G026082P01LogH4 q11EdgeS005G026082P01LogH3 q11EdgeS005G026082P01LogH4_exact hBridge32
theorem q11EdgeS005G026082P01LogH2_exact : hsum (q11EdgeS005G026082P01LogY ^ 2) 2 4 = q11EdgeS005G026082P01LogH2 := by
  have hBridge1 : q11EdgeS005G026082P01LogY = N3.frac (134314435303) (2333337690855) := by simp only [q11EdgeS005G026082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2333337690855 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2333337690855 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5444464779564543550631025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (134314435303 : Int) * (134314435303 : Int) * (5444464779564543550631025 : Int) = (18040367530763772701809 : Int) * 2333337690855 * 2333337690855 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082P01LogY * q11EdgeS005G026082P01LogY) = N3.frac (18040367530763772701809) (5444464779564543550631025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P01LogY ^ 2) = (q11EdgeS005G026082P01LogY * q11EdgeS005G026082P01LogY) := pow_two q11EdgeS005G026082P01LogY
  have hBridge8 : (q11EdgeS005G026082P01LogY ^ 2) = N3.frac (18040367530763772701809) (5444464779564543550631025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082P01LogH2 = N3.frac (830413439498033878797695316355996178539990173383606034540623866944433436576) (4142238000352578999266001843221410147811616443411184737970534616836375609375) := by simp only [q11EdgeS005G026082P01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G026082P01LogH3 = N3.frac (108968923397252509048999968343238628613228361679389) (760816382888582374111787442102331556983676108799375) := by simp only [q11EdgeS005G026082P01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5444464779564543550631025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (760816382888582374111787442102331556983676108799375 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4142238000352578999266001843221410147811616443411184737970534616836375609375 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (18040367530763772701809 : Int) * (108968923397252509048999968343238628613228361679389 : Int) * (4142238000352578999266001843221410147811616443411184737970534616836375609375 : Int) = (1965839427518078944494947711714148977666884701369086946516943577158314701 : Int) * 5444464779564543550631025 * 760816382888582374111787442102331556983676108799375 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G026082P01LogY ^ 2) * q11EdgeS005G026082P01LogH3) = N3.frac (1965839427518078944494947711714148977666884701369086946516943577158314701) (4142238000352578999266001843221410147811616443411184737970534616836375609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4142238000352578999266001843221410147811616443411184737970534616836375609375 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (4142238000352578999266001843221410147811616443411184737970534616836375609375 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4142238000352578999266001843221410147811616443411184737970534616836375609375 + (1965839427518078944494947711714148977666884701369086946516943577158314701 : Int) * 5) * (4142238000352578999266001843221410147811616443411184737970534616836375609375 : Int) = (830413439498033878797695316355996178539990173383606034540623866944433436576 : Int) * 5 * 4142238000352578999266001843221410147811616443411184737970534616836375609375 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G026082P01LogY ^ 2) * q11EdgeS005G026082P01LogH3)) = N3.frac (830413439498033878797695316355996178539990173383606034540623866944433436576) (4142238000352578999266001843221410147811616443411184737970534616836375609375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4142238000352578999266001843221410147811616443411184737970534616836375609375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4142238000352578999266001843221410147811616443411184737970534616836375609375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (830413439498033878797695316355996178539990173383606034540623866944433436576 : Int) * 4142238000352578999266001843221410147811616443411184737970534616836375609375 = (830413439498033878797695316355996178539990173383606034540623866944433436576 : Int) * 4142238000352578999266001843221410147811616443411184737970534616836375609375 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G026082P01LogY ^ 2) * q11EdgeS005G026082P01LogH3)) = q11EdgeS005G026082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G026082P01LogY ^ 2) 2 3 q11EdgeS005G026082P01LogH3 q11EdgeS005G026082P01LogH2 q11EdgeS005G026082P01LogH3_exact hBridge32
theorem q11EdgeS005G026082P01LogH1_exact : hsum (q11EdgeS005G026082P01LogY ^ 2) 1 5 = q11EdgeS005G026082P01LogH1 := by
  have hBridge1 : q11EdgeS005G026082P01LogY = N3.frac (134314435303) (2333337690855) := by simp only [q11EdgeS005G026082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2333337690855 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2333337690855 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5444464779564543550631025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (134314435303 : Int) * (134314435303 : Int) * (5444464779564543550631025 : Int) = (18040367530763772701809 : Int) * 2333337690855 * 2333337690855 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082P01LogY * q11EdgeS005G026082P01LogY) = N3.frac (18040367530763772701809) (5444464779564543550631025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P01LogY ^ 2) = (q11EdgeS005G026082P01LogY * q11EdgeS005G026082P01LogY) := pow_two q11EdgeS005G026082P01LogY
  have hBridge8 : (q11EdgeS005G026082P01LogY ^ 2) = N3.frac (18040367530763772701809) (5444464779564543550631025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082P01LogH1 = N3.frac (7532403930815523427534411089796911085293804788113465489735339326098607615657611085816456310413919109) (22552268901493479691596615821641609686364116787179826937267469269049155668521403565364149700155859375) := by simp only [q11EdgeS005G026082P01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G026082P01LogH2 = N3.frac (830413439498033878797695316355996178539990173383606034540623866944433436576) (4142238000352578999266001843221410147811616443411184737970534616836375609375) := by simp only [q11EdgeS005G026082P01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5444464779564543550631025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4142238000352578999266001843221410147811616443411184737970534616836375609375 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (22552268901493479691596615821641609686364116787179826937267469269049155668521403565364149700155859375 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (18040367530763772701809 : Int) * (830413439498033878797695316355996178539990173383606034540623866944433436576 : Int) * (22552268901493479691596615821641609686364116787179826937267469269049155668521403565364149700155859375 : Int) = (14980963651030197002205815916374523172432525720189843979516236415555726150476564028406410361965984 : Int) * 5444464779564543550631025 * 4142238000352578999266001843221410147811616443411184737970534616836375609375 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G026082P01LogY ^ 2) * q11EdgeS005G026082P01LogH2) = N3.frac (14980963651030197002205815916374523172432525720189843979516236415555726150476564028406410361965984) (22552268901493479691596615821641609686364116787179826937267469269049155668521403565364149700155859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (22552268901493479691596615821641609686364116787179826937267469269049155668521403565364149700155859375 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (22552268901493479691596615821641609686364116787179826937267469269049155668521403565364149700155859375 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 22552268901493479691596615821641609686364116787179826937267469269049155668521403565364149700155859375 + (14980963651030197002205815916374523172432525720189843979516236415555726150476564028406410361965984 : Int) * 3) * (22552268901493479691596615821641609686364116787179826937267469269049155668521403565364149700155859375 : Int) = (7532403930815523427534411089796911085293804788113465489735339326098607615657611085816456310413919109 : Int) * 3 * 22552268901493479691596615821641609686364116787179826937267469269049155668521403565364149700155859375 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G026082P01LogY ^ 2) * q11EdgeS005G026082P01LogH2)) = N3.frac (7532403930815523427534411089796911085293804788113465489735339326098607615657611085816456310413919109) (22552268901493479691596615821641609686364116787179826937267469269049155668521403565364149700155859375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22552268901493479691596615821641609686364116787179826937267469269049155668521403565364149700155859375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (22552268901493479691596615821641609686364116787179826937267469269049155668521403565364149700155859375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (7532403930815523427534411089796911085293804788113465489735339326098607615657611085816456310413919109 : Int) * 22552268901493479691596615821641609686364116787179826937267469269049155668521403565364149700155859375 = (7532403930815523427534411089796911085293804788113465489735339326098607615657611085816456310413919109 : Int) * 22552268901493479691596615821641609686364116787179826937267469269049155668521403565364149700155859375 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G026082P01LogY ^ 2) * q11EdgeS005G026082P01LogH2)) = q11EdgeS005G026082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G026082P01LogY ^ 2) 1 4 q11EdgeS005G026082P01LogH2 q11EdgeS005G026082P01LogH1 q11EdgeS005G026082P01LogH2_exact hBridge32
theorem q11EdgeS005G026082P01LogH0_exact : hsum (q11EdgeS005G026082P01LogY ^ 2) 0 6 = q11EdgeS005G026082P01LogH0 := by
  have hBridge1 : q11EdgeS005G026082P01LogY = N3.frac (134314435303) (2333337690855) := by simp only [q11EdgeS005G026082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2333337690855 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2333337690855 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5444464779564543550631025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (134314435303 : Int) * (134314435303 : Int) * (5444464779564543550631025 : Int) = (18040367530763772701809 : Int) * 2333337690855 * 2333337690855 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082P01LogY * q11EdgeS005G026082P01LogY) = N3.frac (18040367530763772701809) (5444464779564543550631025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P01LogY ^ 2) = (q11EdgeS005G026082P01LogY * q11EdgeS005G026082P01LogY) := pow_two q11EdgeS005G026082P01LogY
  have hBridge8 : (q11EdgeS005G026082P01LogY ^ 2) = N3.frac (18040367530763772701809) (5444464779564543550631025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082P01LogH0 = N3.frac (122920921068752090419247733729056722187018951371451346419761573527160988194588263009857272226317383429104719071755133716077556) (122785033733450008639484331927033671584600146076148988335255189720983757550707100980381577227284039976955790094404132412109375) := by simp only [q11EdgeS005G026082P01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G026082P01LogH1 = N3.frac (7532403930815523427534411089796911085293804788113465489735339326098607615657611085816456310413919109) (22552268901493479691596615821641609686364116787179826937267469269049155668521403565364149700155859375) := by simp only [q11EdgeS005G026082P01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5444464779564543550631025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (22552268901493479691596615821641609686364116787179826937267469269049155668521403565364149700155859375 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (122785033733450008639484331927033671584600146076148988335255189720983757550707100980381577227284039976955790094404132412109375 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (18040367530763772701809 : Int) * (7532403930815523427534411089796911085293804788113465489735339326098607615657611085816456310413919109 : Int) * (122785033733450008639484331927033671584600146076148988335255189720983757550707100980381577227284039976955790094404132412109375 : Int) = (135887335302081779763401802023050602418805295302358084506383806177230643881162029475694999033343452148928977351001303968181 : Int) * 5444464779564543550631025 * 22552268901493479691596615821641609686364116787179826937267469269049155668521403565364149700155859375 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G026082P01LogY ^ 2) * q11EdgeS005G026082P01LogH1) = N3.frac (135887335302081779763401802023050602418805295302358084506383806177230643881162029475694999033343452148928977351001303968181) (122785033733450008639484331927033671584600146076148988335255189720983757550707100980381577227284039976955790094404132412109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (122785033733450008639484331927033671584600146076148988335255189720983757550707100980381577227284039976955790094404132412109375 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (122785033733450008639484331927033671584600146076148988335255189720983757550707100980381577227284039976955790094404132412109375 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 122785033733450008639484331927033671584600146076148988335255189720983757550707100980381577227284039976955790094404132412109375 + (135887335302081779763401802023050602418805295302358084506383806177230643881162029475694999033343452148928977351001303968181 : Int) * 1) * (122785033733450008639484331927033671584600146076148988335255189720983757550707100980381577227284039976955790094404132412109375 : Int) = (122920921068752090419247733729056722187018951371451346419761573527160988194588263009857272226317383429104719071755133716077556 : Int) * 1 * 122785033733450008639484331927033671584600146076148988335255189720983757550707100980381577227284039976955790094404132412109375 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G026082P01LogY ^ 2) * q11EdgeS005G026082P01LogH1)) = N3.frac (122920921068752090419247733729056722187018951371451346419761573527160988194588263009857272226317383429104719071755133716077556) (122785033733450008639484331927033671584600146076148988335255189720983757550707100980381577227284039976955790094404132412109375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (122785033733450008639484331927033671584600146076148988335255189720983757550707100980381577227284039976955790094404132412109375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (122785033733450008639484331927033671584600146076148988335255189720983757550707100980381577227284039976955790094404132412109375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (122920921068752090419247733729056722187018951371451346419761573527160988194588263009857272226317383429104719071755133716077556 : Int) * 122785033733450008639484331927033671584600146076148988335255189720983757550707100980381577227284039976955790094404132412109375 = (122920921068752090419247733729056722187018951371451346419761573527160988194588263009857272226317383429104719071755133716077556 : Int) * 122785033733450008639484331927033671584600146076148988335255189720983757550707100980381577227284039976955790094404132412109375 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G026082P01LogY ^ 2) * q11EdgeS005G026082P01LogH1)) = q11EdgeS005G026082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G026082P01LogY ^ 2) 0 5 q11EdgeS005G026082P01LogH1 q11EdgeS005G026082P01LogH0 q11EdgeS005G026082P01LogH1_exact hBridge32
theorem q11EdgeS005G026082P01LogP0_exact : (q11EdgeS005G026082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G026082P01LogP0 := by
  have hBridge1 : q11EdgeS005G026082P01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G026082P01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G026082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G026082P01LogP1_exact : (q11EdgeS005G026082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G026082P01LogP1 := by
  have hBridge1 : q11EdgeS005G026082P01LogP1 = N3.frac (18040367530763772701809) (5444464779564543550631025) := by simp only [q11EdgeS005G026082P01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082P01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G026082P01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082P01LogY = N3.frac (134314435303) (2333337690855) := by simp only [q11EdgeS005G026082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2333337690855 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2333337690855 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5444464779564543550631025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (134314435303 : Int) * (134314435303 : Int) * (5444464779564543550631025 : Int) = (18040367530763772701809 : Int) * 2333337690855 * 2333337690855 := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082P01LogY * q11EdgeS005G026082P01LogY) = N3.frac (18040367530763772701809) (5444464779564543550631025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P01LogY ^ 2) = (q11EdgeS005G026082P01LogY * q11EdgeS005G026082P01LogY) := pow_two q11EdgeS005G026082P01LogY
  have hBridge10 : (q11EdgeS005G026082P01LogY ^ 2) = N3.frac (18040367530763772701809) (5444464779564543550631025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5444464779564543550631025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5444464779564543550631025 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (18040367530763772701809 : Int) * (5444464779564543550631025 : Int) = (18040367530763772701809 : Int) * 1 * 5444464779564543550631025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082P01LogP0 * (q11EdgeS005G026082P01LogY ^ 2)) = N3.frac (18040367530763772701809) (5444464779564543550631025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5444464779564543550631025 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5444464779564543550631025 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (18040367530763772701809 : Int) * 5444464779564543550631025 = (18040367530763772701809 : Int) * 5444464779564543550631025 := by decide +kernel
  have hBridge19 : (q11EdgeS005G026082P01LogP0 * (q11EdgeS005G026082P01LogY ^ 2)) = q11EdgeS005G026082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P01LogY ^ 2) 0 q11EdgeS005G026082P01LogP0 q11EdgeS005G026082P01LogP1 q11EdgeS005G026082P01LogP0_exact hBridge19
theorem q11EdgeS005G026082P01LogP2_exact : (q11EdgeS005G026082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G026082P01LogP2 := by
  have hBridge1 : q11EdgeS005G026082P01LogP2 = N3.frac (325454860645035781400614260463568619631872481) (29642196735918793796563147094896034687675692550625) := by simp only [q11EdgeS005G026082P01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082P01LogP1 = N3.frac (18040367530763772701809) (5444464779564543550631025) := by simp only [q11EdgeS005G026082P01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082P01LogY = N3.frac (134314435303) (2333337690855) := by simp only [q11EdgeS005G026082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2333337690855 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2333337690855 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5444464779564543550631025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (134314435303 : Int) * (134314435303 : Int) * (5444464779564543550631025 : Int) = (18040367530763772701809 : Int) * 2333337690855 * 2333337690855 := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082P01LogY * q11EdgeS005G026082P01LogY) = N3.frac (18040367530763772701809) (5444464779564543550631025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P01LogY ^ 2) = (q11EdgeS005G026082P01LogY * q11EdgeS005G026082P01LogY) := pow_two q11EdgeS005G026082P01LogY
  have hBridge10 : (q11EdgeS005G026082P01LogY ^ 2) = N3.frac (18040367530763772701809) (5444464779564543550631025) := hBridge9.trans hBridge8
  have hInt11 : (5444464779564543550631025 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5444464779564543550631025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (29642196735918793796563147094896034687675692550625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (18040367530763772701809 : Int) * (18040367530763772701809 : Int) * (29642196735918793796563147094896034687675692550625 : Int) = (325454860645035781400614260463568619631872481 : Int) * 5444464779564543550631025 * 5444464779564543550631025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082P01LogP1 * (q11EdgeS005G026082P01LogY ^ 2)) = N3.frac (325454860645035781400614260463568619631872481) (29642196735918793796563147094896034687675692550625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (29642196735918793796563147094896034687675692550625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (29642196735918793796563147094896034687675692550625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (325454860645035781400614260463568619631872481 : Int) * 29642196735918793796563147094896034687675692550625 = (325454860645035781400614260463568619631872481 : Int) * 29642196735918793796563147094896034687675692550625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G026082P01LogP1 * (q11EdgeS005G026082P01LogY ^ 2)) = q11EdgeS005G026082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P01LogY ^ 2) 1 q11EdgeS005G026082P01LogP1 q11EdgeS005G026082P01LogP2 q11EdgeS005G026082P01LogP1_exact hBridge19
theorem q11EdgeS005G026082P01LogP3_exact : (q11EdgeS005G026082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G026082P01LogP3 := by
  have hBridge1 : q11EdgeS005G026082P01LogP3 = N3.frac (5871325300709951904699549989785752737460227112763045813783126018129) (161385896117632948023350721164470525239413627665370833946903946110508140625) := by simp only [q11EdgeS005G026082P01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082P01LogP2 = N3.frac (325454860645035781400614260463568619631872481) (29642196735918793796563147094896034687675692550625) := by simp only [q11EdgeS005G026082P01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082P01LogY = N3.frac (134314435303) (2333337690855) := by simp only [q11EdgeS005G026082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2333337690855 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2333337690855 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5444464779564543550631025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (134314435303 : Int) * (134314435303 : Int) * (5444464779564543550631025 : Int) = (18040367530763772701809 : Int) * 2333337690855 * 2333337690855 := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082P01LogY * q11EdgeS005G026082P01LogY) = N3.frac (18040367530763772701809) (5444464779564543550631025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P01LogY ^ 2) = (q11EdgeS005G026082P01LogY * q11EdgeS005G026082P01LogY) := pow_two q11EdgeS005G026082P01LogY
  have hBridge10 : (q11EdgeS005G026082P01LogY ^ 2) = N3.frac (18040367530763772701809) (5444464779564543550631025) := hBridge9.trans hBridge8
  have hInt11 : (29642196735918793796563147094896034687675692550625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5444464779564543550631025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (161385896117632948023350721164470525239413627665370833946903946110508140625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (325454860645035781400614260463568619631872481 : Int) * (18040367530763772701809 : Int) * (161385896117632948023350721164470525239413627665370833946903946110508140625 : Int) = (5871325300709951904699549989785752737460227112763045813783126018129 : Int) * 29642196735918793796563147094896034687675692550625 * 5444464779564543550631025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082P01LogP2 * (q11EdgeS005G026082P01LogY ^ 2)) = N3.frac (5871325300709951904699549989785752737460227112763045813783126018129) (161385896117632948023350721164470525239413627665370833946903946110508140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (161385896117632948023350721164470525239413627665370833946903946110508140625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (161385896117632948023350721164470525239413627665370833946903946110508140625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5871325300709951904699549989785752737460227112763045813783126018129 : Int) * 161385896117632948023350721164470525239413627665370833946903946110508140625 = (5871325300709951904699549989785752737460227112763045813783126018129 : Int) * 161385896117632948023350721164470525239413627665370833946903946110508140625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G026082P01LogP2 * (q11EdgeS005G026082P01LogY ^ 2)) = q11EdgeS005G026082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P01LogY ^ 2) 2 q11EdgeS005G026082P01LogP2 q11EdgeS005G026082P01LogP3 q11EdgeS005G026082P01LogP2_exact hBridge19
theorem q11EdgeS005G026082P01LogP4_exact : (q11EdgeS005G026082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G026082P01LogP4 := by
  have hBridge1 : q11EdgeS005G026082P01LogP4 = N3.frac (105920866317479660277526195393449546321571218592860915789469319887757788201810310245095361) (878659827330914793179088928115906870897303251448564685867563737755161909163171567481720118187890625) := by simp only [q11EdgeS005G026082P01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082P01LogP3 = N3.frac (5871325300709951904699549989785752737460227112763045813783126018129) (161385896117632948023350721164470525239413627665370833946903946110508140625) := by simp only [q11EdgeS005G026082P01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082P01LogY = N3.frac (134314435303) (2333337690855) := by simp only [q11EdgeS005G026082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2333337690855 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2333337690855 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5444464779564543550631025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (134314435303 : Int) * (134314435303 : Int) * (5444464779564543550631025 : Int) = (18040367530763772701809 : Int) * 2333337690855 * 2333337690855 := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082P01LogY * q11EdgeS005G026082P01LogY) = N3.frac (18040367530763772701809) (5444464779564543550631025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P01LogY ^ 2) = (q11EdgeS005G026082P01LogY * q11EdgeS005G026082P01LogY) := pow_two q11EdgeS005G026082P01LogY
  have hBridge10 : (q11EdgeS005G026082P01LogY ^ 2) = N3.frac (18040367530763772701809) (5444464779564543550631025) := hBridge9.trans hBridge8
  have hInt11 : (161385896117632948023350721164470525239413627665370833946903946110508140625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5444464779564543550631025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (878659827330914793179088928115906870897303251448564685867563737755161909163171567481720118187890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5871325300709951904699549989785752737460227112763045813783126018129 : Int) * (18040367530763772701809 : Int) * (878659827330914793179088928115906870897303251448564685867563737755161909163171567481720118187890625 : Int) = (105920866317479660277526195393449546321571218592860915789469319887757788201810310245095361 : Int) * 161385896117632948023350721164470525239413627665370833946903946110508140625 * 5444464779564543550631025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082P01LogP3 * (q11EdgeS005G026082P01LogY ^ 2)) = N3.frac (105920866317479660277526195393449546321571218592860915789469319887757788201810310245095361) (878659827330914793179088928115906870897303251448564685867563737755161909163171567481720118187890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (878659827330914793179088928115906870897303251448564685867563737755161909163171567481720118187890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (878659827330914793179088928115906870897303251448564685867563737755161909163171567481720118187890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (105920866317479660277526195393449546321571218592860915789469319887757788201810310245095361 : Int) * 878659827330914793179088928115906870897303251448564685867563737755161909163171567481720118187890625 = (105920866317479660277526195393449546321571218592860915789469319887757788201810310245095361 : Int) * 878659827330914793179088928115906870897303251448564685867563737755161909163171567481720118187890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G026082P01LogP3 * (q11EdgeS005G026082P01LogY ^ 2)) = q11EdgeS005G026082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P01LogY ^ 2) 3 q11EdgeS005G026082P01LogP3 q11EdgeS005G026082P01LogP4 q11EdgeS005G026082P01LogP3_exact hBridge19
theorem q11EdgeS005G026082P01LogP5_exact : (q11EdgeS005G026082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G026082P01LogP5 := by
  have hBridge1 : q11EdgeS005G026082P01LogP5 = N3.frac (1910851357544230200951365708593992407171331760259732102177088551245769857461542270682723336738837326861822208049) (4783832483121428908031857088066246944854551145823986558516435963155211333144432505729152359504572986115160653028732431640625) := by simp only [q11EdgeS005G026082P01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082P01LogP4 = N3.frac (105920866317479660277526195393449546321571218592860915789469319887757788201810310245095361) (878659827330914793179088928115906870897303251448564685867563737755161909163171567481720118187890625) := by simp only [q11EdgeS005G026082P01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082P01LogY = N3.frac (134314435303) (2333337690855) := by simp only [q11EdgeS005G026082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2333337690855 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2333337690855 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5444464779564543550631025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (134314435303 : Int) * (134314435303 : Int) * (5444464779564543550631025 : Int) = (18040367530763772701809 : Int) * 2333337690855 * 2333337690855 := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082P01LogY * q11EdgeS005G026082P01LogY) = N3.frac (18040367530763772701809) (5444464779564543550631025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P01LogY ^ 2) = (q11EdgeS005G026082P01LogY * q11EdgeS005G026082P01LogY) := pow_two q11EdgeS005G026082P01LogY
  have hBridge10 : (q11EdgeS005G026082P01LogY ^ 2) = N3.frac (18040367530763772701809) (5444464779564543550631025) := hBridge9.trans hBridge8
  have hInt11 : (878659827330914793179088928115906870897303251448564685867563737755161909163171567481720118187890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5444464779564543550631025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4783832483121428908031857088066246944854551145823986558516435963155211333144432505729152359504572986115160653028732431640625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (105920866317479660277526195393449546321571218592860915789469319887757788201810310245095361 : Int) * (18040367530763772701809 : Int) * (4783832483121428908031857088066246944854551145823986558516435963155211333144432505729152359504572986115160653028732431640625 : Int) = (1910851357544230200951365708593992407171331760259732102177088551245769857461542270682723336738837326861822208049 : Int) * 878659827330914793179088928115906870897303251448564685867563737755161909163171567481720118187890625 * 5444464779564543550631025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082P01LogP4 * (q11EdgeS005G026082P01LogY ^ 2)) = N3.frac (1910851357544230200951365708593992407171331760259732102177088551245769857461542270682723336738837326861822208049) (4783832483121428908031857088066246944854551145823986558516435963155211333144432505729152359504572986115160653028732431640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4783832483121428908031857088066246944854551145823986558516435963155211333144432505729152359504572986115160653028732431640625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4783832483121428908031857088066246944854551145823986558516435963155211333144432505729152359504572986115160653028732431640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1910851357544230200951365708593992407171331760259732102177088551245769857461542270682723336738837326861822208049 : Int) * 4783832483121428908031857088066246944854551145823986558516435963155211333144432505729152359504572986115160653028732431640625 = (1910851357544230200951365708593992407171331760259732102177088551245769857461542270682723336738837326861822208049 : Int) * 4783832483121428908031857088066246944854551145823986558516435963155211333144432505729152359504572986115160653028732431640625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G026082P01LogP4 * (q11EdgeS005G026082P01LogY ^ 2)) = q11EdgeS005G026082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P01LogY ^ 2) 4 q11EdgeS005G026082P01LogP4 q11EdgeS005G026082P01LogP5 q11EdgeS005G026082P01LogP4_exact hBridge19
theorem q11EdgeS005G026082P01LogP6_exact : (q11EdgeS005G026082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G026082P01LogP6 := by
  have hBridge1 : q11EdgeS005G026082P01LogP6 = N3.frac (34472460786756807160195345214274182164861499986098695068316458053095253760164358600562687974467981415389091654878677448024582836660641) (26045407465691413445577280575412810500257343295714633767109042277698222423681644308048693555864590045792174455813500071526886108082861644394775390625) := by simp only [q11EdgeS005G026082P01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082P01LogP5 = N3.frac (1910851357544230200951365708593992407171331760259732102177088551245769857461542270682723336738837326861822208049) (4783832483121428908031857088066246944854551145823986558516435963155211333144432505729152359504572986115160653028732431640625) := by simp only [q11EdgeS005G026082P01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082P01LogY = N3.frac (134314435303) (2333337690855) := by simp only [q11EdgeS005G026082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2333337690855 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2333337690855 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5444464779564543550631025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (134314435303 : Int) * (134314435303 : Int) * (5444464779564543550631025 : Int) = (18040367530763772701809 : Int) * 2333337690855 * 2333337690855 := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082P01LogY * q11EdgeS005G026082P01LogY) = N3.frac (18040367530763772701809) (5444464779564543550631025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P01LogY ^ 2) = (q11EdgeS005G026082P01LogY * q11EdgeS005G026082P01LogY) := pow_two q11EdgeS005G026082P01LogY
  have hBridge10 : (q11EdgeS005G026082P01LogY ^ 2) = N3.frac (18040367530763772701809) (5444464779564543550631025) := hBridge9.trans hBridge8
  have hInt11 : (4783832483121428908031857088066246944854551145823986558516435963155211333144432505729152359504572986115160653028732431640625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5444464779564543550631025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (26045407465691413445577280575412810500257343295714633767109042277698222423681644308048693555864590045792174455813500071526886108082861644394775390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1910851357544230200951365708593992407171331760259732102177088551245769857461542270682723336738837326861822208049 : Int) * (18040367530763772701809 : Int) * (26045407465691413445577280575412810500257343295714633767109042277698222423681644308048693555864590045792174455813500071526886108082861644394775390625 : Int) = (34472460786756807160195345214274182164861499986098695068316458053095253760164358600562687974467981415389091654878677448024582836660641 : Int) * 4783832483121428908031857088066246944854551145823986558516435963155211333144432505729152359504572986115160653028732431640625 * 5444464779564543550631025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082P01LogP5 * (q11EdgeS005G026082P01LogY ^ 2)) = N3.frac (34472460786756807160195345214274182164861499986098695068316458053095253760164358600562687974467981415389091654878677448024582836660641) (26045407465691413445577280575412810500257343295714633767109042277698222423681644308048693555864590045792174455813500071526886108082861644394775390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (26045407465691413445577280575412810500257343295714633767109042277698222423681644308048693555864590045792174455813500071526886108082861644394775390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (26045407465691413445577280575412810500257343295714633767109042277698222423681644308048693555864590045792174455813500071526886108082861644394775390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (34472460786756807160195345214274182164861499986098695068316458053095253760164358600562687974467981415389091654878677448024582836660641 : Int) * 26045407465691413445577280575412810500257343295714633767109042277698222423681644308048693555864590045792174455813500071526886108082861644394775390625 = (34472460786756807160195345214274182164861499986098695068316458053095253760164358600562687974467981415389091654878677448024582836660641 : Int) * 26045407465691413445577280575412810500257343295714633767109042277698222423681644308048693555864590045792174455813500071526886108082861644394775390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G026082P01LogP5 * (q11EdgeS005G026082P01LogY ^ 2)) = q11EdgeS005G026082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P01LogY ^ 2) 5 q11EdgeS005G026082P01LogP5 q11EdgeS005G026082P01LogP6 q11EdgeS005G026082P01LogP5_exact hBridge19
def q11EdgeS005G026082P01LogPositive : QI := ⟨((-158850107675 : Rat) / 274877906944), ((-317700215349 : Rat) / 549755813888)⟩
theorem q11EdgeS005G026082P01LogPositive_exact : logPos q11EdgeS005G026082P01LogArgument q11EdgeS005G026082P01LogK = q11EdgeS005G026082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G026082P01LogArgument q11EdgeS005G026082P01LogK q11EdgeS005G026082P01LogDown q11EdgeS005G026082P01LogUp q11EdgeS005G026082P01LogY q11EdgeS005G026082P01LogH0 q11EdgeS005G026082P01LogP6 q11EdgeS005G026082P01LogPositive
    q11EdgeS005G026082P01LogDown_exact q11EdgeS005G026082P01LogUp_exact q11EdgeS005G026082P01LogY_exact q11EdgeS005G026082P01LogH0_exact q11EdgeS005G026082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G026082P01LogDown = N3.frac (1233826063079) (1099511627776) := by simp only [q11EdgeS005G026082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G026082P01LogUp = N3.frac (154228257885) (137438953472) := by simp only [q11EdgeS005G026082P01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G026082P01LogY = N3.frac (134314435303) (2333337690855) := by simp only [q11EdgeS005G026082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G026082P01LogH0 = N3.frac (122920921068752090419247733729056722187018951371451346419761573527160988194588263009857272226317383429104719071755133716077556) (122785033733450008639484331927033671584600146076148988335255189720983757550707100980381577227284039976955790094404132412109375) := by simp only [q11EdgeS005G026082P01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G026082P01LogP6 = N3.frac (34472460786756807160195345214274182164861499986098695068316458053095253760164358600562687974467981415389091654878677448024582836660641) (26045407465691413445577280575412810500257343295714633767109042277698222423681644308048693555864590045792174455813500071526886108082861644394775390625) := by simp only [q11EdgeS005G026082P01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1233826063079 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G026082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2333337690855 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2333337690855 ≤ (134314435303 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G026082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2333337690855 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (122785033733450008639484331927033671584600146076148988335255189720983757550707100980381577227284039976955790094404132412109375 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (286498947083161522731434171236577099605043333623817169433128674970715172582328077574014856064293795343025530671299020779640950302197265625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (134314435303 : Int) * (122920921068752090419247733729056722187018951371451346419761573527160988194588263009857272226317383429104719071755133716077556 : Int) * (286498947083161522731434171236577099605043333623817169433128674970715172582328077574014856064293795343025530671299020779640950302197265625 : Int) = (16510054100274072263562055877880760043405601610415704989909306548199342062127572026760622641705764970532730076975245122166212866292359468 : Int) * 2333337690855 * 122785033733450008639484331927033671584600146076148988335255189720983757550707100980381577227284039976955790094404132412109375 := by decide +kernel
  have hBridge21 : (q11EdgeS005G026082P01LogY * q11EdgeS005G026082P01LogH0) = N3.frac (16510054100274072263562055877880760043405601610415704989909306548199342062127572026760622641705764970532730076975245122166212866292359468) (286498947083161522731434171236577099605043333623817169433128674970715172582328077574014856064293795343025530671299020779640950302197265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (286498947083161522731434171236577099605043333623817169433128674970715172582328077574014856064293795343025530671299020779640950302197265625 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (286498947083161522731434171236577099605043333623817169433128674970715172582328077574014856064293795343025530671299020779640950302197265625 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (16510054100274072263562055877880760043405601610415704989909306548199342062127572026760622641705764970532730076975245122166212866292359468 : Int) * (286498947083161522731434171236577099605043333623817169433128674970715172582328077574014856064293795343025530671299020779640950302197265625 : Int) = (33020108200548144527124111755761520086811203220831409979818613096398684124255144053521245283411529941065460153950490244332425732584718936 : Int) * 1 * 286498947083161522731434171236577099605043333623817169433128674970715172582328077574014856064293795343025530671299020779640950302197265625 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G026082P01LogY * q11EdgeS005G026082P01LogH0)) = N3.frac (33020108200548144527124111755761520086811203220831409979818613096398684124255144053521245283411529941065460153950490244332425732584718936) (286498947083161522731434171236577099605043333623817169433128674970715172582328077574014856064293795343025530671299020779640950302197265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2333337690855 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (26045407465691413445577280575412810500257343295714633767109042277698222423681644308048693555864590045792174455813500071526886108082861644394775390625 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (60772730913373980285104391070284172941056166788879798971178222557234939974611509397391792912540601480509931053957188487431921765482642340332553363987318115234375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (134314435303 : Int) * (34472460786756807160195345214274182164861499986098695068316458053095253760164358600562687974467981415389091654878677448024582836660641 : Int) * (60772730913373980285104391070284172941056166788879798971178222557234939974611509397391792912540601480509931053957188487431921765482642340332553363987318115234375 : Int) = (4630149104078051654512904851624380312485526419838388578126116070302575800065963221901768773342455805662284519651139326406902976568219882161009223 : Int) * 2333337690855 * 26045407465691413445577280575412810500257343295714633767109042277698222423681644308048693555864590045792174455813500071526886108082861644394775390625 := by decide +kernel
  have hBridge31 : (q11EdgeS005G026082P01LogY * q11EdgeS005G026082P01LogP6) = N3.frac (4630149104078051654512904851624380312485526419838388578126116070302575800065963221901768773342455805662284519651139326406902976568219882161009223) (60772730913373980285104391070284172941056166788879798971178222557234939974611509397391792912540601480509931053957188487431921765482642340332553363987318115234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2333337690855 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2333337690855 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (5444464779564543550631025 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (134314435303 : Int) * (134314435303 : Int) * (5444464779564543550631025 : Int) = (18040367530763772701809 : Int) * 2333337690855 * 2333337690855 := by decide +kernel
  have hBridge36 : (q11EdgeS005G026082P01LogY * q11EdgeS005G026082P01LogY) = N3.frac (18040367530763772701809) (5444464779564543550631025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G026082P01LogY ^ 2) = (q11EdgeS005G026082P01LogY * q11EdgeS005G026082P01LogY) := pow_two q11EdgeS005G026082P01LogY
  have hBridge38 : (q11EdgeS005G026082P01LogY ^ 2) = N3.frac (18040367530763772701809) (5444464779564543550631025) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (5444464779564543550631025 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (5444464779564543550631025 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 5444464779564543550631025 - (18040367530763772701809 : Int) * 1) * (5444464779564543550631025 : Int) = (5426424412033779777929216 : Int) * 1 * 5444464779564543550631025 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G026082P01LogY ^ 2)) = N3.frac (5426424412033779777929216) (5444464779564543550631025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (60772730913373980285104391070284172941056166788879798971178222557234939974611509397391792912540601480509931053957188487431921765482642340332553363987318115234375 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (5444464779564543550631025 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (60571358979508120203832625021097097220178951717735361983444885801316106320688123175685697852162321390379755226070192923708579664100199263423360611123200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5426424412033779777929216 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4630149104078051654512904851624380312485526419838388578126116070302575800065963221901768773342455805662284519651139326406902976568219882161009223 : Int) * 5444464779564543550631025 * (60571358979508120203832625021097097220178951717735361983444885801316106320688123175685697852162321390379755226070192923708579664100199263423360611123200000000000 : Int) = (4630149104078051654512904851624380312485526419838388578126116070302575800065963221901768773342455805662284519651139326406902976568219882161009223 : Int) * 60772730913373980285104391070284172941056166788879798971178222557234939974611509397391792912540601480509931053957188487431921765482642340332553363987318115234375 * (5426424412033779777929216 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G026082P01LogY * q11EdgeS005G026082P01LogP6) / ((1 : Rat) - (q11EdgeS005G026082P01LogY ^ 2))) = N3.frac (4630149104078051654512904851624380312485526419838388578126116070302575800065963221901768773342455805662284519651139326406902976568219882161009223) (60571358979508120203832625021097097220178951717735361983444885801316106320688123175685697852162321390379755226070192923708579664100199263423360611123200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (60571358979508120203832625021097097220178951717735361983444885801316106320688123175685697852162321390379755226070192923708579664100199263423360611123200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (30285679489754060101916312510548548610089475858867680991722442900658053160344061587842848926081160695189877613035096461854289832050099631711680305561600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (4630149104078051654512904851624380312485526419838388578126116070302575800065963221901768773342455805662284519651139326406902976568219882161009223 : Int) * (30285679489754060101916312510548548610089475858867680991722442900658053160344061587842848926081160695189877613035096461854289832050099631711680305561600000000000 : Int) = (4630149104078051654512904851624380312485526419838388578126116070302575800065963221901768773342455805662284519651139326406902976568219882161009223 : Int) * 1 * 60571358979508120203832625021097097220178951717735361983444885801316106320688123175685697852162321390379755226070192923708579664100199263423360611123200000000000 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G026082P01LogY * q11EdgeS005G026082P01LogP6) / ((1 : Rat) - (q11EdgeS005G026082P01LogY ^ 2)))) = N3.frac (4630149104078051654512904851624380312485526419838388578126116070302575800065963221901768773342455805662284519651139326406902976568219882161009223) (30285679489754060101916312510548548610089475858867680991722442900658053160344061587842848926081160695189877613035096461854289832050099631711680305561600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-1 : Int)
  have hBridge60 : (q11EdgeS005G026082P01LogK : Rat) = (-1 : Rat) := by simp only [q11EdgeS005G026082P01LogK, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
  have hBridge61 : (q11EdgeS005G026082P01LogK : Rat) = N3.frac (-1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (-1 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (q11EdgeS005G026082P01LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((154228257885 : Int) * 1099511627776 - (1233826063079 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G026082P01LogUp - q11EdgeS005G026082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1233826063079 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1233826063079 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1233826063079 : Int) = (1 : Int) * 1099511627776 * (1233826063079 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G026082P01LogUp - q11EdgeS005G026082P01LogDown) / q11EdgeS005G026082P01LogDown) = N3.frac (1) (1233826063079) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (286498947083161522731434171236577099605043333623817169433128674970715172582328077574014856064293795343025530671299020779640950302197265625 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (30285679489754060101916312510548548610089475858867680991722442900658053160344061587842848926081160695189877613035096461854289832050099631711680305561600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (2331997320711062627847556063312238242976889641132811436362628103350670093346492742263899367308249373529620576203702427562780317067857671641799383528243200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((33020108200548144527124111755761520086811203220831409979818613096398684124255144053521245283411529941065460153950490244332425732584718936 : Int) * 30285679489754060101916312510548548610089475858867680991722442900658053160344061587842848926081160695189877613035096461854289832050099631711680305561600000000000 - (4630149104078051654512904851624380312485526419838388578126116070302575800065963221901768773342455805662284519651139326406902976568219882161009223 : Int) * 286498947083161522731434171236577099605043333623817169433128674970715172582328077574014856064293795343025530671299020779640950302197265625) * (2331997320711062627847556063312238242976889641132811436362628103350670093346492742263899367308249373529620576203702427562780317067857671641799383528243200000000000 : Int) = (268771681841176526226774500960299195297300725376067623293099485295143467573844158374260842957300228136413365141881105644091840097845146104164461818261872796541093 : Int) * 286498947083161522731434171236577099605043333623817169433128674970715172582328077574014856064293795343025530671299020779640950302197265625 * 30285679489754060101916312510548548610089475858867680991722442900658053160344061587842848926081160695189877613035096461854289832050099631711680305561600000000000 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G026082P01LogY * q11EdgeS005G026082P01LogH0)) - ((2 : Rat) * ((q11EdgeS005G026082P01LogY * q11EdgeS005G026082P01LogP6) / ((1 : Rat) - (q11EdgeS005G026082P01LogY ^ 2))))) = N3.frac (268771681841176526226774500960299195297300725376067623293099485295143467573844158374260842957300228136413365141881105644091840097845146104164461818261872796541093) (2331997320711062627847556063312238242976889641132811436362628103350670093346492742263899367308249373529620576203702427562780317067857671641799383528243200000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (-1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G026082P01LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (2331997320711062627847556063312238242976889641132811436362628103350670093346492742263899367308249373529620576203702427562780317067857671641799383528243200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (22773411335068970975073789680783576591571187901687611683228790071783887630336843186170892258869622788375200939489281519167776533865797574626947104768000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((268771681841176526226774500960299195297300725376067623293099485295143467573844158374260842957300228136413365141881105644091840097845146104164461818261872796541093 : Int) * 500000000000000000000 + (-346573590279972654709 : Int) * 2331997320711062627847556063312238242976889641132811436362628103350670093346492742263899367308249373529620576203702427562780317067857671641799383528243200000000000) * (22773411335068970975073789680783576591571187901687611683228790071783887630336843186170892258869622788375200939489281519167776533865797574626947104768000000000000000000000 : Int) = (-13160602403154717679459486300216368803874593510314255515827702360326590512909838835868834384260229227549237431334359276471925910508642811490590443846979995211315411776899 : Int) * 2331997320711062627847556063312238242976889641132811436362628103350670093346492742263899367308249373529620576203702427562780317067857671641799383528243200000000000 * 500000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G026082P01LogY * q11EdgeS005G026082P01LogH0)) - ((2 : Rat) * ((q11EdgeS005G026082P01LogY * q11EdgeS005G026082P01LogP6) / ((1 : Rat) - (q11EdgeS005G026082P01LogY ^ 2))))) + ((q11EdgeS005G026082P01LogK : Rat) * L2.hi)) = N3.frac (-13160602403154717679459486300216368803874593510314255515827702360326590512909838835868834384260229227549237431334359276471925910508642811490590443846979995211315411776899) (22773411335068970975073789680783576591571187901687611683228790071783887630336843186170892258869622788375200939489281519167776533865797574626947104768000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (286498947083161522731434171236577099605043333623817169433128674970715172582328077574014856064293795343025530671299020779640950302197265625 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (30285679489754060101916312510548548610089475858867680991722442900658053160344061587842848926081160695189877613035096461854289832050099631711680305561600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (466399464142212525569511212662447648595377928226562287272525620670134018669298548452779873461649874705924115240740485512556063413571534328359876705648640000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((33020108200548144527124111755761520086811203220831409979818613096398684124255144053521245283411529941065460153950490244332425732584718936 : Int) * 30285679489754060101916312510548548610089475858867680991722442900658053160344061587842848926081160695189877613035096461854289832050099631711680305561600000000000 + (4630149104078051654512904851624380312485526419838388578126116070302575800065963221901768773342455805662284519651139326406902976568219882161009223 : Int) * 286498947083161522731434171236577099605043333623817169433128674970715172582328077574014856064293795343025530671299020779640950302197265625) * (466399464142212525569511212662447648595377928226562287272525620670134018669298548452779873461649874705924115240740485512556063413571534328359876705648640000000000 : Int) = (53754336368235447853947305796050798056929575106127149212833628081396899799143796994186810623127280201760891976015035527181573274660282553444570664824745118392287 : Int) * 286498947083161522731434171236577099605043333623817169433128674970715172582328077574014856064293795343025530671299020779640950302197265625 * 30285679489754060101916312510548548610089475858867680991722442900658053160344061587842848926081160695189877613035096461854289832050099631711680305561600000000000 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G026082P01LogY * q11EdgeS005G026082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G026082P01LogY * q11EdgeS005G026082P01LogP6) / ((1 : Rat) - (q11EdgeS005G026082P01LogY ^ 2))))) = N3.frac (53754336368235447853947305796050798056929575106127149212833628081396899799143796994186810623127280201760891976015035527181573274660282553444570664824745118392287) (466399464142212525569511212662447648595377928226562287272525620670134018669298548452779873461649874705924115240740485512556063413571534328359876705648640000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (466399464142212525569511212662447648595377928226562287272525620670134018669298548452779873461649874705924115240740485512556063413571534328359876705648640000000000 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1233826063079 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (466399464142212525569511212662447648595377928226562287272525620670134018669298548452779873461649874705924115240740485512556063413571534328359876705648640000000000 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((53754336368235447853947305796050798056929575106127149212833628081396899799143796994186810623127280201760891976015035527181573274660282553444570664824745118392287 : Int) * 1233826063079 + (1 : Int) * 466399464142212525569511212662447648595377928226562287272525620670134018669298548452779873461649874705924115240740485512556063413571534328359876705648640000000000) * (466399464142212525569511212662447648595377928226562287272525620670134018669298548452779873461649874705924115240740485512556063413571534328359876705648640000000000 : Int) = (53754336368613458562343526211769322070488757192819868511775716859964143119860812676431038195061368852373921595010443938602124715070511997285686386388905118392287 : Int) * 466399464142212525569511212662447648595377928226562287272525620670134018669298548452779873461649874705924115240740485512556063413571534328359876705648640000000000 * 1233826063079 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G026082P01LogY * q11EdgeS005G026082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G026082P01LogY * q11EdgeS005G026082P01LogP6) / ((1 : Rat) - (q11EdgeS005G026082P01LogY ^ 2))))) + ((q11EdgeS005G026082P01LogUp - q11EdgeS005G026082P01LogDown) / q11EdgeS005G026082P01LogDown)) = N3.frac (53754336368613458562343526211769322070488757192819868511775716859964143119860812676431038195061368852373921595010443938602124715070511997285686386388905118392287) (466399464142212525569511212662447648595377928226562287272525620670134018669298548452779873461649874705924115240740485512556063413571534328359876705648640000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (-1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G026082P01LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (466399464142212525569511212662447648595377928226562287272525620670134018669298548452779873461649874705924115240740485512556063413571534328359876705648640000000000 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (22773411335068970975073789680783576591571187901687611683228790071783887630336843186170892258869622788375200939489281519167776533865797574626947104768000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((53754336368613458562343526211769322070488757192819868511775716859964143119860812676431038195061368852373921595010443938602124715070511997285686386388905118392287 : Int) * 1000000000000000000000 + (-693147180559945309417 : Int) * 466399464142212525569511212662447648595377928226562287272525620670134018669298548452779873461649874705924115240740485512556063413571534328359876705648640000000000) * (22773411335068970975073789680783576591571187901687611683228790071783887630336843186170892258869622788375200939489281519167776533865797574626947104768000000000000000000000 : Int) = (-13160602403136253162005627634012672732751638269578474680781257158707351650977978160954332254266546523762907917657802993049578214671620191277438584171682041431411687328381 : Int) * 466399464142212525569511212662447648595377928226562287272525620670134018669298548452779873461649874705924115240740485512556063413571534328359876705648640000000000 * 1000000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G026082P01LogY * q11EdgeS005G026082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G026082P01LogY * q11EdgeS005G026082P01LogP6) / ((1 : Rat) - (q11EdgeS005G026082P01LogY ^ 2))))) + ((q11EdgeS005G026082P01LogUp - q11EdgeS005G026082P01LogDown) / q11EdgeS005G026082P01LogDown)) + ((q11EdgeS005G026082P01LogK : Rat) * L2.lo)) = N3.frac (-13160602403136253162005627634012672732751638269578474680781257158707351650977978160954332254266546523762907917657802993049578214671620191277438584171682041431411687328381) (22773411335068970975073789680783576591571187901687611683228790071783887630336843186170892258869622788375200939489281519167776533865797574626947104768000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (22773411335068970975073789680783576591571187901687611683228790071783887630336843186170892258869622788375200939489281519167776533865797574626947104768000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (-635400430700 : Int) * 22773411335068970975073789680783576591571187901687611683228790071783887630336843186170892258869622788375200939489281519167776533865797574626947104768000000000000000000000 ≤ (-13160602403154717679459486300216368803874593510314255515827702360326590512909838835868834384260229227549237431334359276471925910508642811490590443846979995211315411776899 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (-13160602403154717679459486300216368803874593510314255515827702360326590512909838835868834384260229227549237431334359276471925910508642811490590443846979995211315411776899 : Int) * 1099511627776 < ((-635400430700 : Int)+1) * 22773411335068970975073789680783576591571187901687611683228790071783887630336843186170892258869622788375200939489281519167776533865797574626947104768000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G026082P01LogY * q11EdgeS005G026082P01LogH0)) - ((2 : Rat) * ((q11EdgeS005G026082P01LogY * q11EdgeS005G026082P01LogP6) / ((1 : Rat) - (q11EdgeS005G026082P01LogY ^ 2))))) + ((q11EdgeS005G026082P01LogK : Rat) * L2.hi))) = N3.frac (-635400430700) 1099511627776 := root129_rdn_cert (-635400430700 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (22773411335068970975073789680783576591571187901687611683228790071783887630336843186170892258869622788375200939489281519167776533865797574626947104768000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((-635400430698 : Int)-1) * 22773411335068970975073789680783576591571187901687611683228790071783887630336843186170892258869622788375200939489281519167776533865797574626947104768000000000000000000000 < (-13160602403136253162005627634012672732751638269578474680781257158707351650977978160954332254266546523762907917657802993049578214671620191277438584171682041431411687328381 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (-13160602403136253162005627634012672732751638269578474680781257158707351650977978160954332254266546523762907917657802993049578214671620191277438584171682041431411687328381 : Int) * 1099511627776 ≤ (-635400430698 : Int) * 22773411335068970975073789680783576591571187901687611683228790071783887630336843186170892258869622788375200939489281519167776533865797574626947104768000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G026082P01LogY * q11EdgeS005G026082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G026082P01LogY * q11EdgeS005G026082P01LogP6) / ((1 : Rat) - (q11EdgeS005G026082P01LogY ^ 2))))) + ((q11EdgeS005G026082P01LogUp - q11EdgeS005G026082P01LogDown) / q11EdgeS005G026082P01LogDown)) + ((q11EdgeS005G026082P01LogK : Rat) * L2.lo))) = N3.frac (-635400430698) 1099511627776 := root129_rup_cert (-635400430698 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G026082P01LogPositive.lo = N3.frac (-158850107675) (274877906944) := by simp only [q11EdgeS005G026082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G026082P01LogPositive.hi = N3.frac (-317700215349) (549755813888) := by simp only [q11EdgeS005G026082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (-635400430700 : Int) * 274877906944 = (-158850107675 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G026082P01LogY * q11EdgeS005G026082P01LogH0)) - ((2 : Rat) * ((q11EdgeS005G026082P01LogY * q11EdgeS005G026082P01LogP6) / ((1 : Rat) - (q11EdgeS005G026082P01LogY ^ 2))))) + ((q11EdgeS005G026082P01LogK : Rat) * L2.hi))) = q11EdgeS005G026082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (-635400430698 : Int) * 549755813888 = (-317700215349 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G026082P01LogY * q11EdgeS005G026082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G026082P01LogY * q11EdgeS005G026082P01LogP6) / ((1 : Rat) - (q11EdgeS005G026082P01LogY ^ 2))))) + ((q11EdgeS005G026082P01LogUp - q11EdgeS005G026082P01LogDown) / q11EdgeS005G026082P01LogDown)) + ((q11EdgeS005G026082P01LogK : Rat) * L2.lo))) = q11EdgeS005G026082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G026082P01LogValue : QI := ⟨((-158850107675 : Rat) / 274877906944), ((-317700215349 : Rat) / 549755813888)⟩
theorem q11EdgeS005G026082P01LogValue_exact : logI q11EdgeS005G026082P01LogArgument = q11EdgeS005G026082P01LogValue := by
  refine q11LogI082_exact q11EdgeS005G026082P01LogArgument q11EdgeS005G026082P01LogK q11EdgeS005G026082P01LogPositive q11EdgeS005G026082P01LogValue q11EdgeS005G026082P01LogK_exact q11EdgeS005G026082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G026082P01LogArgument = N3.frac (19570095176087731629373733579560234673640449) (34879385104058013817584622604728662006250000) := by simp only [q11EdgeS005G026082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (34879385104058013817584622604728662006250000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 34879385104058013817584622604728662006250000 < (19570095176087731629373733579560234673640449 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G026082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G026082P01LogPositive.lo = N3.frac (-158850107675) (274877906944) := by simp only [q11EdgeS005G026082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G026082P01LogPositive.hi = N3.frac (-317700215349) (549755813888) := by simp only [q11EdgeS005G026082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G026082P01LogValue.lo = N3.frac (-158850107675) (274877906944) := by simp only [q11EdgeS005G026082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G026082P01LogValue.hi = N3.frac (-317700215349) (549755813888) := by simp only [q11EdgeS005G026082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-158850107675 : Int) * 274877906944 = (-158850107675 : Int) * 274877906944 := by decide +kernel
  have hBridge16 : q11EdgeS005G026082P01LogPositive.lo = q11EdgeS005G026082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-317700215349 : Int) * 549755813888 = (-317700215349 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G026082P01LogPositive.hi = q11EdgeS005G026082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G026082P01AtanMagnitude : Rat := ((1503891687768963451393 : Rat) / 4160337121862500000000)
def q11EdgeS005G026082P01AtanReduced : Rat := ((1503891687768963451393 : Rat) / 4160337121862500000000)
def q11EdgeS005G026082P01AtanRatio : Rat := ((1855229629213353805572 : Rat) / 18145240175218963451393)
def q11EdgeS005G026082P01AtanDown : Rat := ((112417721111 : Rat) / 1099511627776)
def q11EdgeS005G026082P01AtanUp : Rat := ((14052215139 : Rat) / 137438953472)
def q11EdgeS005G026082P01AtanIndex : Nat := 1
theorem q11EdgeS005G026082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G026082P01AtanArgument = q11EdgeS005G026082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS005G026082P01AtanArgument = N3.frac (-1503891687768963451393) (4160337121862500000000) := by simp only [q11EdgeS005G026082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (4160337121862500000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-1503891687768963451393 : Int) * 1 < (0 : Int) * 4160337121862500000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G026082P01AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G026082P01AtanArgument) = N3.frac (1503891687768963451393) (4160337121862500000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-1503891687768963451393) (4160337121862500000000))
  have hBridge8 : q11EdgeS005G026082P01AtanMagnitude = N3.frac (1503891687768963451393) (4160337121862500000000) := by simp only [q11EdgeS005G026082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (4160337121862500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (4160337121862500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1503891687768963451393 : Int) * 4160337121862500000000 = (1503891687768963451393 : Int) * 4160337121862500000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G026082P01AtanArgument) = q11EdgeS005G026082P01AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G026082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS005G026082P01AtanMagnitude = q11EdgeS005G026082P01AtanReduced := by
  have hBridge1 : q11EdgeS005G026082P01AtanMagnitude = N3.frac (1503891687768963451393) (4160337121862500000000) := by simp only [q11EdgeS005G026082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (4160337121862500000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (1503891687768963451393 : Int) * 1 ≤ (1 : Int) * 4160337121862500000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G026082P01AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G026082P01AtanReduced = N3.frac (1503891687768963451393) (4160337121862500000000) := by simp only [q11EdgeS005G026082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (4160337121862500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4160337121862500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1503891687768963451393 : Int) * 4160337121862500000000 = (1503891687768963451393 : Int) * 4160337121862500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G026082P01AtanMagnitude = q11EdgeS005G026082P01AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G026082P01AtanIndex_exact : atIdx q11EdgeS005G026082P01AtanReduced = q11EdgeS005G026082P01AtanIndex := by
  have hBridge1 : q11EdgeS005G026082P01AtanReduced = N3.frac (1503891687768963451393) (4160337121862500000000) := by simp only [q11EdgeS005G026082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (4160337121862500000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 4160337121862500000000 ≤ (1503891687768963451393 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G026082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (4160337121862500000000 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (1503891687768963451393 : Int) * 8 < (3 : Int) * 4160337121862500000000 := by decide +kernel
  have hBridge25 : q11EdgeS005G026082P01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G026082P01AtanIndex]
theorem q11EdgeS005G026082P01AtanRatio_exact : (q11EdgeS005G026082P01AtanReduced - (q11EdgeS005G026082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS005G026082P01AtanReduced * ((q11EdgeS005G026082P01AtanIndex : Rat) / 4)) = q11EdgeS005G026082P01AtanRatio := by
  have hBridge1 : q11EdgeS005G026082P01AtanReduced = N3.frac (1503891687768963451393) (4160337121862500000000) := by simp only [q11EdgeS005G026082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G026082P01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G026082P01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G026082P01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G026082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4160337121862500000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4160337121862500000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((1503891687768963451393 : Int) * 4 - (1 : Int) * 4160337121862500000000) * (4160337121862500000000 : Int) = (463807407303338451393 : Int) * 4160337121862500000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G026082P01AtanReduced - ((q11EdgeS005G026082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (463807407303338451393) (4160337121862500000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4160337121862500000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (16641348487450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1503891687768963451393 : Int) * (1 : Int) * (16641348487450000000000 : Int) = (1503891687768963451393 : Int) * 4160337121862500000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G026082P01AtanReduced * ((q11EdgeS005G026082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (1503891687768963451393) (16641348487450000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (16641348487450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (16641348487450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 16641348487450000000000 + (1503891687768963451393 : Int) * 1) * (16641348487450000000000 : Int) = (18145240175218963451393 : Int) * 1 * 16641348487450000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G026082P01AtanReduced * ((q11EdgeS005G026082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (18145240175218963451393) (16641348487450000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4160337121862500000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (16641348487450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (18145240175218963451393 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (18145240175218963451393 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (463807407303338451393 : Int) * 16641348487450000000000 * (18145240175218963451393 : Int) = (1855229629213353805572 : Int) * 4160337121862500000000 * (18145240175218963451393 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G026082P01AtanReduced - ((q11EdgeS005G026082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G026082P01AtanReduced * ((q11EdgeS005G026082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1855229629213353805572) (18145240175218963451393) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G026082P01AtanRatio = N3.frac (1855229629213353805572) (18145240175218963451393) := by simp only [q11EdgeS005G026082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (18145240175218963451393 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (18145240175218963451393 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (1855229629213353805572 : Int) * 18145240175218963451393 = (1855229629213353805572 : Int) * 18145240175218963451393 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G026082P01AtanReduced - ((q11EdgeS005G026082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G026082P01AtanReduced * ((q11EdgeS005G026082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G026082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G026082P01AtanDown_exact : rdn q11EdgeS005G026082P01AtanRatio = q11EdgeS005G026082P01AtanDown := by
  have hBridge1 : q11EdgeS005G026082P01AtanRatio = N3.frac (1855229629213353805572) (18145240175218963451393) := by simp only [q11EdgeS005G026082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (18145240175218963451393 : Nat) := by decide +kernel
  have hInt3 : (112417721111 : Int) * 18145240175218963451393 ≤ (1855229629213353805572 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (1855229629213353805572 : Int) * 1099511627776 < ((112417721111 : Int)+1) * 18145240175218963451393 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G026082P01AtanRatio) = N3.frac (112417721111) 1099511627776 := root129_rdn_cert (112417721111 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G026082P01AtanDown = N3.frac (112417721111) (1099511627776) := by simp only [q11EdgeS005G026082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (112417721111 : Int) * 1099511627776 = (112417721111 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G026082P01AtanRatio) = q11EdgeS005G026082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G026082P01AtanUp_exact : rup q11EdgeS005G026082P01AtanRatio = q11EdgeS005G026082P01AtanUp := by
  have hBridge1 : q11EdgeS005G026082P01AtanRatio = N3.frac (1855229629213353805572) (18145240175218963451393) := by simp only [q11EdgeS005G026082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (18145240175218963451393 : Nat) := by decide +kernel
  have hInt3 : ((112417721112 : Int)-1) * 18145240175218963451393 < (1855229629213353805572 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (1855229629213353805572 : Int) * 1099511627776 ≤ (112417721112 : Int) * 18145240175218963451393 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G026082P01AtanRatio) = N3.frac (112417721112) 1099511627776 := root129_rup_cert (112417721112 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G026082P01AtanUp = N3.frac (14052215139) (137438953472) := by simp only [q11EdgeS005G026082P01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (112417721112 : Int) * 137438953472 = (14052215139 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G026082P01AtanRatio) = q11EdgeS005G026082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G026082P01AtanH0 : Rat := ((8916511798925130309159007980150110115348390422412594114221589818579338155777250005872861019263312864102924291786169678924373 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G026082P01AtanH1 : Rat := ((2451705668154639697797267086607459618703546887283711711217896226174307678281809547119120779531960827 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G026082P01AtanH2 : Rat := ((1215356024774584191502315790330952948857345506381757963600852800157015680693 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G026082P01AtanH3 : Rat := ((143522310669280902955578937151772017975372355850015 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G026082P01AtanH4 : Rat := ((13184444319582805746099047 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G026082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G026082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G026082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G026082P01AtanP1 : Rat := ((12637744019790575074321 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G026082P01AtanP2 : Rat := ((159712573909752443195766405420335654673611041 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G026082P01AtanP3 : Rat := ((2018406625813334164756634879548180457541614207968470018736021178161 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G026082P01AtanP4 : Rat := ((25508106264878136819313898533952088078405882048480235557276952319648401374463462557103681 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G026082P01AtanP5 : Rat := ((322364917405146176358291903608962961427142563887039433229368758054978574085523411530272780983215182313077675601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G026082P01AtanP6 : Rat := ((4073965307127168758628779170732621775388667102375757477583263567828729470761702042162905750989855481834300678519656928497506503341921 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G026082P01AtanH6_exact : hsum (-q11EdgeS005G026082P01AtanDown ^ 2) 6 0 = q11EdgeS005G026082P01AtanH6 := by
  have hBridge1 : q11EdgeS005G026082P01AtanDown = N3.frac (112417721111) (1099511627776) := by simp only [q11EdgeS005G026082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (112417721111 : Int) * (112417721111 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12637744019790575074321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G026082P01AtanDown * q11EdgeS005G026082P01AtanDown) = N3.frac (12637744019790575074321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P01AtanDown ^ 2) = (q11EdgeS005G026082P01AtanDown * q11EdgeS005G026082P01AtanDown) := pow_two q11EdgeS005G026082P01AtanDown
  have hBridge8 : (q11EdgeS005G026082P01AtanDown ^ 2) = N3.frac (12637744019790575074321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082P01AtanDown ^ 2)) = N3.frac (-12637744019790575074321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12637744019790575074321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082P01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G026082P01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G026082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G026082P01AtanH5_exact : hsum (-q11EdgeS005G026082P01AtanDown ^ 2) 5 1 = q11EdgeS005G026082P01AtanH5 := by
  have hBridge1 : q11EdgeS005G026082P01AtanDown = N3.frac (112417721111) (1099511627776) := by simp only [q11EdgeS005G026082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (112417721111 : Int) * (112417721111 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12637744019790575074321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G026082P01AtanDown * q11EdgeS005G026082P01AtanDown) = N3.frac (12637744019790575074321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P01AtanDown ^ 2) = (q11EdgeS005G026082P01AtanDown * q11EdgeS005G026082P01AtanDown) := pow_two q11EdgeS005G026082P01AtanDown
  have hBridge8 : (q11EdgeS005G026082P01AtanDown ^ 2) = N3.frac (12637744019790575074321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082P01AtanDown ^ 2)) = N3.frac (-12637744019790575074321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12637744019790575074321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082P01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G026082P01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G026082P01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G026082P01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-12637744019790575074321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G026082P01AtanDown ^ 2)) * q11EdgeS005G026082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G026082P01AtanDown ^ 2)) * q11EdgeS005G026082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G026082P01AtanDown ^ 2)) * q11EdgeS005G026082P01AtanH6)) = q11EdgeS005G026082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G026082P01AtanDown ^ 2) 5 0 q11EdgeS005G026082P01AtanH6 q11EdgeS005G026082P01AtanH5 q11EdgeS005G026082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_11da3f78111b3ddc : q11EdgeS005G026082P01AtanH4 = N3.frac (13184444319582805746099047) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G026082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P01AtanH4_exact : hsum (-q11EdgeS005G026082P01AtanDown ^ 2) 4 2 = q11EdgeS005G026082P01AtanH4 := by
  have hBridge1 : q11EdgeS005G026082P01AtanDown = N3.frac (112417721111) (1099511627776) := by simp only [q11EdgeS005G026082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (112417721111 : Int) * (112417721111 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12637744019790575074321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G026082P01AtanDown * q11EdgeS005G026082P01AtanDown) = N3.frac (12637744019790575074321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P01AtanDown ^ 2) = (q11EdgeS005G026082P01AtanDown * q11EdgeS005G026082P01AtanDown) := pow_two q11EdgeS005G026082P01AtanDown
  have hBridge8 : (q11EdgeS005G026082P01AtanDown ^ 2) = N3.frac (12637744019790575074321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082P01AtanDown ^ 2)) = N3.frac (-12637744019790575074321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12637744019790575074321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082P01AtanH4 = N3.frac (13184444319582805746099047) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_11da3f78111b3ddc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G026082P01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G026082P01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-12637744019790575074321 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-12637744019790575074321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G026082P01AtanDown ^ 2)) * q11EdgeS005G026082P01AtanH5) = N3.frac (-12637744019790575074321) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-12637744019790575074321 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13184444319582805746099047 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G026082P01AtanDown ^ 2)) * q11EdgeS005G026082P01AtanH5)) = N3.frac (13184444319582805746099047) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13184444319582805746099047 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13184444319582805746099047 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G026082P01AtanDown ^ 2)) * q11EdgeS005G026082P01AtanH5)) = q11EdgeS005G026082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G026082P01AtanDown ^ 2) 4 1 q11EdgeS005G026082P01AtanH5 q11EdgeS005G026082P01AtanH4 q11EdgeS005G026082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_19ef83d3e7efe96b : q11EdgeS005G026082P01AtanH3 = N3.frac (143522310669280902955578937151772017975372355850015) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G026082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P01AtanH3_exact : hsum (-q11EdgeS005G026082P01AtanDown ^ 2) 3 3 = q11EdgeS005G026082P01AtanH3 := by
  have hBridge1 : q11EdgeS005G026082P01AtanDown = N3.frac (112417721111) (1099511627776) := by simp only [q11EdgeS005G026082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (112417721111 : Int) * (112417721111 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12637744019790575074321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G026082P01AtanDown * q11EdgeS005G026082P01AtanDown) = N3.frac (12637744019790575074321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P01AtanDown ^ 2) = (q11EdgeS005G026082P01AtanDown * q11EdgeS005G026082P01AtanDown) := pow_two q11EdgeS005G026082P01AtanDown
  have hBridge8 : (q11EdgeS005G026082P01AtanDown ^ 2) = N3.frac (12637744019790575074321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082P01AtanDown ^ 2)) = N3.frac (-12637744019790575074321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12637744019790575074321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082P01AtanH3 = N3.frac (143522310669280902955578937151772017975372355850015) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_19ef83d3e7efe96b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G026082P01AtanH4 = N3.frac (13184444319582805746099047) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_11da3f78111b3ddc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-12637744019790575074321 : Int) * (13184444319582805746099047 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-166621632354069420940837326734285852937852272087 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G026082P01AtanDown ^ 2)) * q11EdgeS005G026082P01AtanH4) = N3.frac (-166621632354069420940837326734285852937852272087) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-166621632354069420940837326734285852937852272087 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143522310669280902955578937151772017975372355850015 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G026082P01AtanDown ^ 2)) * q11EdgeS005G026082P01AtanH4)) = N3.frac (143522310669280902955578937151772017975372355850015) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143522310669280902955578937151772017975372355850015 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143522310669280902955578937151772017975372355850015 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G026082P01AtanDown ^ 2)) * q11EdgeS005G026082P01AtanH4)) = q11EdgeS005G026082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G026082P01AtanDown ^ 2) 3 2 q11EdgeS005G026082P01AtanH4 q11EdgeS005G026082P01AtanH3 q11EdgeS005G026082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1ba3f212f69a30a3 : q11EdgeS005G026082P01AtanH2 = N3.frac (1215356024774584191502315790330952948857345506381757963600852800157015680693) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G026082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P01AtanH2_exact : hsum (-q11EdgeS005G026082P01AtanDown ^ 2) 2 4 = q11EdgeS005G026082P01AtanH2 := by
  have hBridge1 : q11EdgeS005G026082P01AtanDown = N3.frac (112417721111) (1099511627776) := by simp only [q11EdgeS005G026082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (112417721111 : Int) * (112417721111 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12637744019790575074321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G026082P01AtanDown * q11EdgeS005G026082P01AtanDown) = N3.frac (12637744019790575074321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P01AtanDown ^ 2) = (q11EdgeS005G026082P01AtanDown * q11EdgeS005G026082P01AtanDown) := pow_two q11EdgeS005G026082P01AtanDown
  have hBridge8 : (q11EdgeS005G026082P01AtanDown ^ 2) = N3.frac (12637744019790575074321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082P01AtanDown ^ 2)) = N3.frac (-12637744019790575074321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12637744019790575074321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082P01AtanH2 = N3.frac (1215356024774584191502315790330952948857345506381757963600852800157015680693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1ba3f212f69a30a3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G026082P01AtanH3 = N3.frac (143522310669280902955578937151772017975372355850015) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_19ef83d3e7efe96b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-12637744019790575074321 : Int) * (143522310669280902955578937151772017975372355850015 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1813798223367229779781875536777916522220166830609194875484059467753964815 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G026082P01AtanDown ^ 2)) * q11EdgeS005G026082P01AtanH3) = N3.frac (-1813798223367229779781875536777916522220166830609194875484059467753964815) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1813798223367229779781875536777916522220166830609194875484059467753964815 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1215356024774584191502315790330952948857345506381757963600852800157015680693 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G026082P01AtanDown ^ 2)) * q11EdgeS005G026082P01AtanH3)) = N3.frac (1215356024774584191502315790330952948857345506381757963600852800157015680693) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1215356024774584191502315790330952948857345506381757963600852800157015680693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1215356024774584191502315790330952948857345506381757963600852800157015680693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G026082P01AtanDown ^ 2)) * q11EdgeS005G026082P01AtanH3)) = q11EdgeS005G026082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G026082P01AtanDown ^ 2) 2 3 q11EdgeS005G026082P01AtanH3 q11EdgeS005G026082P01AtanH2 q11EdgeS005G026082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5bb284f05f8422e2 : q11EdgeS005G026082P01AtanH1 = N3.frac (2451705668154639697797267086607459618703546887283711711217896226174307678281809547119120779531960827) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G026082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P01AtanH1_exact : hsum (-q11EdgeS005G026082P01AtanDown ^ 2) 1 5 = q11EdgeS005G026082P01AtanH1 := by
  have hBridge1 : q11EdgeS005G026082P01AtanDown = N3.frac (112417721111) (1099511627776) := by simp only [q11EdgeS005G026082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (112417721111 : Int) * (112417721111 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12637744019790575074321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G026082P01AtanDown * q11EdgeS005G026082P01AtanDown) = N3.frac (12637744019790575074321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P01AtanDown ^ 2) = (q11EdgeS005G026082P01AtanDown * q11EdgeS005G026082P01AtanDown) := pow_two q11EdgeS005G026082P01AtanDown
  have hBridge8 : (q11EdgeS005G026082P01AtanDown ^ 2) = N3.frac (12637744019790575074321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082P01AtanDown ^ 2)) = N3.frac (-12637744019790575074321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12637744019790575074321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082P01AtanH1 = N3.frac (2451705668154639697797267086607459618703546887283711711217896226174307678281809547119120779531960827) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5bb284f05f8422e2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G026082P01AtanH2 = N3.frac (1215356024774584191502315790330952948857345506381757963600852800157015680693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1ba3f212f69a30a3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-12637744019790575074321 : Int) * (1215356024774584191502315790330952948857345506381757963600852800157015680693 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-15359358334011447368982984018373073662576836038222238070936830860356104994830288157400430879784453 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G026082P01AtanDown ^ 2)) * q11EdgeS005G026082P01AtanH2) = N3.frac (-15359358334011447368982984018373073662576836038222238070936830860356104994830288157400430879784453) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-15359358334011447368982984018373073662576836038222238070936830860356104994830288157400430879784453 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2451705668154639697797267086607459618703546887283711711217896226174307678281809547119120779531960827 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G026082P01AtanDown ^ 2)) * q11EdgeS005G026082P01AtanH2)) = N3.frac (2451705668154639697797267086607459618703546887283711711217896226174307678281809547119120779531960827) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2451705668154639697797267086607459618703546887283711711217896226174307678281809547119120779531960827 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2451705668154639697797267086607459618703546887283711711217896226174307678281809547119120779531960827 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G026082P01AtanDown ^ 2)) * q11EdgeS005G026082P01AtanH2)) = q11EdgeS005G026082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G026082P01AtanDown ^ 2) 1 4 q11EdgeS005G026082P01AtanH2 q11EdgeS005G026082P01AtanH1 q11EdgeS005G026082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_65a5ae1ef58d4f5a : q11EdgeS005G026082P01AtanH0 = N3.frac (8916511798925130309159007980150110115348390422412594114221589818579338155777250005872861019263312864102924291786169678924373) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G026082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P01AtanH0_exact : hsum (-q11EdgeS005G026082P01AtanDown ^ 2) 0 6 = q11EdgeS005G026082P01AtanH0 := by
  have hBridge1 : q11EdgeS005G026082P01AtanDown = N3.frac (112417721111) (1099511627776) := by simp only [q11EdgeS005G026082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (112417721111 : Int) * (112417721111 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12637744019790575074321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G026082P01AtanDown * q11EdgeS005G026082P01AtanDown) = N3.frac (12637744019790575074321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P01AtanDown ^ 2) = (q11EdgeS005G026082P01AtanDown * q11EdgeS005G026082P01AtanDown) := pow_two q11EdgeS005G026082P01AtanDown
  have hBridge8 : (q11EdgeS005G026082P01AtanDown ^ 2) = N3.frac (12637744019790575074321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082P01AtanDown ^ 2)) = N3.frac (-12637744019790575074321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12637744019790575074321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082P01AtanH0 = N3.frac (8916511798925130309159007980150110115348390422412594114221589818579338155777250005872861019263312864102924291786169678924373) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_65a5ae1ef58d4f5a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G026082P01AtanH1 = N3.frac (2451705668154639697797267086607459618703546887283711711217896226174307678281809547119120779531960827) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5bb284f05f8422e2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-12637744019790575074321 : Int) * (2451705668154639697797267086607459618703546887283711711217896226174307678281809547119120779531960827 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-30984028646007953998751950840326029204040149740665357736644851834005854511104733518860129852364721822480199099400385623467 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G026082P01AtanDown ^ 2)) * q11EdgeS005G026082P01AtanH1) = N3.frac (-30984028646007953998751950840326029204040149740665357736644851834005854511104733518860129852364721822480199099400385623467) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-30984028646007953998751950840326029204040149740665357736644851834005854511104733518860129852364721822480199099400385623467 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8916511798925130309159007980150110115348390422412594114221589818579338155777250005872861019263312864102924291786169678924373 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G026082P01AtanDown ^ 2)) * q11EdgeS005G026082P01AtanH1)) = N3.frac (8916511798925130309159007980150110115348390422412594114221589818579338155777250005872861019263312864102924291786169678924373) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8916511798925130309159007980150110115348390422412594114221589818579338155777250005872861019263312864102924291786169678924373 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8916511798925130309159007980150110115348390422412594114221589818579338155777250005872861019263312864102924291786169678924373 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G026082P01AtanDown ^ 2)) * q11EdgeS005G026082P01AtanH1)) = q11EdgeS005G026082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G026082P01AtanDown ^ 2) 0 5 q11EdgeS005G026082P01AtanH1 q11EdgeS005G026082P01AtanH0 q11EdgeS005G026082P01AtanH1_exact hBridge33
theorem q11EdgeS005G026082P01AtanP0_exact : (q11EdgeS005G026082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G026082P01AtanP0 := by
  have hBridge1 : q11EdgeS005G026082P01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G026082P01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G026082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e73fc7addc0e45ca : q11EdgeS005G026082P01AtanP1 = N3.frac (12637744019790575074321) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G026082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P01AtanP1_exact : (q11EdgeS005G026082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G026082P01AtanP1 := by
  have hBridge1 : q11EdgeS005G026082P01AtanP1 = N3.frac (12637744019790575074321) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e73fc7addc0e45ca
  have hBridge2 : q11EdgeS005G026082P01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G026082P01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082P01AtanDown = N3.frac (112417721111) (1099511627776) := by simp only [q11EdgeS005G026082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (112417721111 : Int) * (112417721111 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12637744019790575074321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G026082P01AtanDown * q11EdgeS005G026082P01AtanDown) = N3.frac (12637744019790575074321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P01AtanDown ^ 2) = (q11EdgeS005G026082P01AtanDown * q11EdgeS005G026082P01AtanDown) := pow_two q11EdgeS005G026082P01AtanDown
  have hBridge10 : (q11EdgeS005G026082P01AtanDown ^ 2) = N3.frac (12637744019790575074321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (12637744019790575074321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12637744019790575074321 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G026082P01AtanP0 * (q11EdgeS005G026082P01AtanDown ^ 2)) = N3.frac (12637744019790575074321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12637744019790575074321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (12637744019790575074321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082P01AtanP0 * (q11EdgeS005G026082P01AtanDown ^ 2)) = q11EdgeS005G026082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P01AtanDown ^ 2) 0 q11EdgeS005G026082P01AtanP0 q11EdgeS005G026082P01AtanP1 q11EdgeS005G026082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_19403bf67c563d43 : q11EdgeS005G026082P01AtanP2 = N3.frac (159712573909752443195766405420335654673611041) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G026082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P01AtanP2_exact : (q11EdgeS005G026082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G026082P01AtanP2 := by
  have hBridge1 : q11EdgeS005G026082P01AtanP2 = N3.frac (159712573909752443195766405420335654673611041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_19403bf67c563d43
  have hBridge2 : q11EdgeS005G026082P01AtanP1 = N3.frac (12637744019790575074321) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e73fc7addc0e45ca
  have hBridge3 : q11EdgeS005G026082P01AtanDown = N3.frac (112417721111) (1099511627776) := by simp only [q11EdgeS005G026082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (112417721111 : Int) * (112417721111 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12637744019790575074321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G026082P01AtanDown * q11EdgeS005G026082P01AtanDown) = N3.frac (12637744019790575074321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P01AtanDown ^ 2) = (q11EdgeS005G026082P01AtanDown * q11EdgeS005G026082P01AtanDown) := pow_two q11EdgeS005G026082P01AtanDown
  have hBridge10 : (q11EdgeS005G026082P01AtanDown ^ 2) = N3.frac (12637744019790575074321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12637744019790575074321 : Int) * (12637744019790575074321 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (159712573909752443195766405420335654673611041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G026082P01AtanP1 * (q11EdgeS005G026082P01AtanDown ^ 2)) = N3.frac (159712573909752443195766405420335654673611041) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (159712573909752443195766405420335654673611041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (159712573909752443195766405420335654673611041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082P01AtanP1 * (q11EdgeS005G026082P01AtanDown ^ 2)) = q11EdgeS005G026082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P01AtanDown ^ 2) 1 q11EdgeS005G026082P01AtanP1 q11EdgeS005G026082P01AtanP2 q11EdgeS005G026082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_fa0cfa064d6e2d4f : q11EdgeS005G026082P01AtanP3 = N3.frac (2018406625813334164756634879548180457541614207968470018736021178161) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G026082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P01AtanP3_exact : (q11EdgeS005G026082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G026082P01AtanP3 := by
  have hBridge1 : q11EdgeS005G026082P01AtanP3 = N3.frac (2018406625813334164756634879548180457541614207968470018736021178161) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fa0cfa064d6e2d4f
  have hBridge2 : q11EdgeS005G026082P01AtanP2 = N3.frac (159712573909752443195766405420335654673611041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_19403bf67c563d43
  have hBridge3 : q11EdgeS005G026082P01AtanDown = N3.frac (112417721111) (1099511627776) := by simp only [q11EdgeS005G026082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (112417721111 : Int) * (112417721111 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12637744019790575074321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G026082P01AtanDown * q11EdgeS005G026082P01AtanDown) = N3.frac (12637744019790575074321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P01AtanDown ^ 2) = (q11EdgeS005G026082P01AtanDown * q11EdgeS005G026082P01AtanDown) := pow_two q11EdgeS005G026082P01AtanDown
  have hBridge10 : (q11EdgeS005G026082P01AtanDown ^ 2) = N3.frac (12637744019790575074321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (159712573909752443195766405420335654673611041 : Int) * (12637744019790575074321 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2018406625813334164756634879548180457541614207968470018736021178161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G026082P01AtanP2 * (q11EdgeS005G026082P01AtanDown ^ 2)) = N3.frac (2018406625813334164756634879548180457541614207968470018736021178161) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2018406625813334164756634879548180457541614207968470018736021178161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2018406625813334164756634879548180457541614207968470018736021178161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082P01AtanP2 * (q11EdgeS005G026082P01AtanDown ^ 2)) = q11EdgeS005G026082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P01AtanDown ^ 2) 2 q11EdgeS005G026082P01AtanP2 q11EdgeS005G026082P01AtanP3 q11EdgeS005G026082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5fd9b4f79502504f : q11EdgeS005G026082P01AtanP4 = N3.frac (25508106264878136819313898533952088078405882048480235557276952319648401374463462557103681) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G026082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P01AtanP4_exact : (q11EdgeS005G026082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G026082P01AtanP4 := by
  have hBridge1 : q11EdgeS005G026082P01AtanP4 = N3.frac (25508106264878136819313898533952088078405882048480235557276952319648401374463462557103681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5fd9b4f79502504f
  have hBridge2 : q11EdgeS005G026082P01AtanP3 = N3.frac (2018406625813334164756634879548180457541614207968470018736021178161) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fa0cfa064d6e2d4f
  have hBridge3 : q11EdgeS005G026082P01AtanDown = N3.frac (112417721111) (1099511627776) := by simp only [q11EdgeS005G026082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (112417721111 : Int) * (112417721111 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12637744019790575074321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G026082P01AtanDown * q11EdgeS005G026082P01AtanDown) = N3.frac (12637744019790575074321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P01AtanDown ^ 2) = (q11EdgeS005G026082P01AtanDown * q11EdgeS005G026082P01AtanDown) := pow_two q11EdgeS005G026082P01AtanDown
  have hBridge10 : (q11EdgeS005G026082P01AtanDown ^ 2) = N3.frac (12637744019790575074321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2018406625813334164756634879548180457541614207968470018736021178161 : Int) * (12637744019790575074321 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (25508106264878136819313898533952088078405882048480235557276952319648401374463462557103681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G026082P01AtanP3 * (q11EdgeS005G026082P01AtanDown ^ 2)) = N3.frac (25508106264878136819313898533952088078405882048480235557276952319648401374463462557103681) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25508106264878136819313898533952088078405882048480235557276952319648401374463462557103681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (25508106264878136819313898533952088078405882048480235557276952319648401374463462557103681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082P01AtanP3 * (q11EdgeS005G026082P01AtanDown ^ 2)) = q11EdgeS005G026082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P01AtanDown ^ 2) 3 q11EdgeS005G026082P01AtanP3 q11EdgeS005G026082P01AtanP4 q11EdgeS005G026082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_91501ff4de277765 : q11EdgeS005G026082P01AtanP5 = N3.frac (322364917405146176358291903608962961427142563887039433229368758054978574085523411530272780983215182313077675601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G026082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P01AtanP5_exact : (q11EdgeS005G026082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G026082P01AtanP5 := by
  have hBridge1 : q11EdgeS005G026082P01AtanP5 = N3.frac (322364917405146176358291903608962961427142563887039433229368758054978574085523411530272780983215182313077675601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_91501ff4de277765
  have hBridge2 : q11EdgeS005G026082P01AtanP4 = N3.frac (25508106264878136819313898533952088078405882048480235557276952319648401374463462557103681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5fd9b4f79502504f
  have hBridge3 : q11EdgeS005G026082P01AtanDown = N3.frac (112417721111) (1099511627776) := by simp only [q11EdgeS005G026082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (112417721111 : Int) * (112417721111 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12637744019790575074321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G026082P01AtanDown * q11EdgeS005G026082P01AtanDown) = N3.frac (12637744019790575074321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P01AtanDown ^ 2) = (q11EdgeS005G026082P01AtanDown * q11EdgeS005G026082P01AtanDown) := pow_two q11EdgeS005G026082P01AtanDown
  have hBridge10 : (q11EdgeS005G026082P01AtanDown ^ 2) = N3.frac (12637744019790575074321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (25508106264878136819313898533952088078405882048480235557276952319648401374463462557103681 : Int) * (12637744019790575074321 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (322364917405146176358291903608962961427142563887039433229368758054978574085523411530272780983215182313077675601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G026082P01AtanP4 * (q11EdgeS005G026082P01AtanDown ^ 2)) = N3.frac (322364917405146176358291903608962961427142563887039433229368758054978574085523411530272780983215182313077675601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (322364917405146176358291903608962961427142563887039433229368758054978574085523411530272780983215182313077675601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (322364917405146176358291903608962961427142563887039433229368758054978574085523411530272780983215182313077675601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082P01AtanP4 * (q11EdgeS005G026082P01AtanDown ^ 2)) = q11EdgeS005G026082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P01AtanDown ^ 2) 4 q11EdgeS005G026082P01AtanP4 q11EdgeS005G026082P01AtanP5 q11EdgeS005G026082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a124ff5bef91a74c : q11EdgeS005G026082P01AtanP6 = N3.frac (4073965307127168758628779170732621775388667102375757477583263567828729470761702042162905750989855481834300678519656928497506503341921) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G026082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P01AtanP6_exact : (q11EdgeS005G026082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G026082P01AtanP6 := by
  have hBridge1 : q11EdgeS005G026082P01AtanP6 = N3.frac (4073965307127168758628779170732621775388667102375757477583263567828729470761702042162905750989855481834300678519656928497506503341921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a124ff5bef91a74c
  have hBridge2 : q11EdgeS005G026082P01AtanP5 = N3.frac (322364917405146176358291903608962961427142563887039433229368758054978574085523411530272780983215182313077675601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_91501ff4de277765
  have hBridge3 : q11EdgeS005G026082P01AtanDown = N3.frac (112417721111) (1099511627776) := by simp only [q11EdgeS005G026082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (112417721111 : Int) * (112417721111 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12637744019790575074321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G026082P01AtanDown * q11EdgeS005G026082P01AtanDown) = N3.frac (12637744019790575074321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P01AtanDown ^ 2) = (q11EdgeS005G026082P01AtanDown * q11EdgeS005G026082P01AtanDown) := pow_two q11EdgeS005G026082P01AtanDown
  have hBridge10 : (q11EdgeS005G026082P01AtanDown ^ 2) = N3.frac (12637744019790575074321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (322364917405146176358291903608962961427142563887039433229368758054978574085523411530272780983215182313077675601 : Int) * (12637744019790575074321 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (4073965307127168758628779170732621775388667102375757477583263567828729470761702042162905750989855481834300678519656928497506503341921 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G026082P01AtanP5 * (q11EdgeS005G026082P01AtanDown ^ 2)) = N3.frac (4073965307127168758628779170732621775388667102375757477583263567828729470761702042162905750989855481834300678519656928497506503341921) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4073965307127168758628779170732621775388667102375757477583263567828729470761702042162905750989855481834300678519656928497506503341921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (4073965307127168758628779170732621775388667102375757477583263567828729470761702042162905750989855481834300678519656928497506503341921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082P01AtanP5 * (q11EdgeS005G026082P01AtanDown ^ 2)) = q11EdgeS005G026082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P01AtanDown ^ 2) 5 q11EdgeS005G026082P01AtanP5 q11EdgeS005G026082P01AtanP6 q11EdgeS005G026082P01AtanP5_exact hBridge19
def q11EdgeS005G026082P01AtanSeries : QI := ⟨((15753344528722141454251250014481281984153541894719611147943229536518635949374652228536325373807319776769415836639272397009634819462391811340770616394703367589649 : Rat) / (45045 * 2 ^ 520)), ((15753344528865934459957521589364427667218720283259144489092851307849308008756259280715762576812623717686383830689393808698911958956887540076900751196984458588399 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G026082P01AtanShifted : QI := ⟨((5114563453866622657200892961061171807444727501579771061218883981626245736794136384683090873059008052296366119919543382067575287756435943954553786229152808670933603449262659649 : Rat) / (4295825958251953125 * 2 ^ 520)), ((5114563453880335826872475792013218106203857799243855943823628271446499800548006457877446837309711039756009359233023438078606386297802996412974758552735298373090375786639566783 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G026082P01AtanPositive : QI := ⟨((5114563453866622657200892961061171807444727501579771061218883981626245736794136384683090873059008052296366119919543382067575287756435943954553786229152808670933603449262659649 : Rat) / (4295825958251953125 * 2 ^ 520)), ((5114563453880335826872475792013218106203857799243855943823628271446499800548006457877446837309711039756009359233023438078606386297802996412974758552735298373090375786639566783 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G026082P01AtanValue : QI := ⟨((-381385321651 : Rat) / 1099511627776), ((-381385321649 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_02372d3b81780aff : q11EdgeS005G026082P01AtanSeries.lo = N3.frac (15753344528722141454251250014481281984153541894719611147943229536518635949374652228536325373807319776769415836639272397009634819462391811340770616394703367589649) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G026082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7f399190000a39e9 : q11EdgeS005G026082P01AtanSeries.hi = N3.frac (15753344528865934459957521589364427667218720283259144489092851307849308008756259280715762576812623717686383830689393808698911958956887540076900751196984458588399) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G026082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P01AtanSeries_exact : atser q11EdgeS005G026082P01AtanRatio = q11EdgeS005G026082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G026082P01AtanRatio q11EdgeS005G026082P01AtanDown q11EdgeS005G026082P01AtanUp q11EdgeS005G026082P01AtanH0 q11EdgeS005G026082P01AtanP6 q11EdgeS005G026082P01AtanSeries
    q11EdgeS005G026082P01AtanDown_exact q11EdgeS005G026082P01AtanUp_exact q11EdgeS005G026082P01AtanH0_exact q11EdgeS005G026082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G026082P01AtanDown = N3.frac (112417721111) (1099511627776) := by simp only [q11EdgeS005G026082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G026082P01AtanUp = N3.frac (14052215139) (137438953472) := by simp only [q11EdgeS005G026082P01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G026082P01AtanH0 = N3.frac (8916511798925130309159007980150110115348390422412594114221589818579338155777250005872861019263312864102924291786169678924373) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_65a5ae1ef58d4f5a
  have hBridge7 : q11EdgeS005G026082P01AtanP6 = N3.frac (4073965307127168758628779170732621775388667102375757477583263567828729470761702042162905750989855481834300678519656928497506503341921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a124ff5bef91a74c
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (112417721111 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G026082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (112417721111 : Int) * (8916511798925130309159007980150110115348390422412594114221589818579338155777250005872861019263312864102924291786169678924373 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (1002373936694506208664370568065938502863175395109522488906602763080089123023127964598738402187206304230661186233564811012244578374538403 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G026082P01AtanDown * q11EdgeS005G026082P01AtanH0) = N3.frac (1002373936694506208664370568065938502863175395109522488906602763080089123023127964598738402187206304230661186233564811012244578374538403) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (112417721111 : Int) * (4073965307127168758628779170732621775388667102375757477583263567828729470761702042162905750989855481834300678519656928497506503341921 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (457985895712511518118562171593825728295488861944898389642328158049376941457555648915548701944155585747042940391540860919231554351600864452994231 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G026082P01AtanDown * q11EdgeS005G026082P01AtanP6) = N3.frac (457985895712511518118562171593825728295488861944898389642328158049376941457555648915548701944155585747042940391540860919231554351600864452994231) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (457985895712511518118562171593825728295488861944898389642328158049376941457555648915548701944155585747042940391540860919231554351600864452994231 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (457985895712511518118562171593825728295488861944898389642328158049376941457555648915548701944155585747042940391540860919231554351600864452994231 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G026082P01AtanDown * q11EdgeS005G026082P01AtanP6) / (13 : Rat)) = N3.frac (457985895712511518118562171593825728295488861944898389642328158049376941457555648915548701944155585747042940391540860919231554351600864452994231) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((1002373936694506208664370568065938502863175395109522488906602763080089123023127964598738402187206304230661186233564811012244578374538403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (457985895712511518118562171593825728295488861944898389642328158049376941457555648915548701944155585747042940391540860919231554351600864452994231 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15753344528722141454251250014481281984153541894719611147943229536518635949374652228536325373807319776769415836639272397009634819462391811340770616394703367589649 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G026082P01AtanDown * q11EdgeS005G026082P01AtanH0) - ((q11EdgeS005G026082P01AtanDown * q11EdgeS005G026082P01AtanP6) / (13 : Rat))) = N3.frac (15753344528722141454251250014481281984153541894719611147943229536518635949374652228536325373807319776769415836639272397009634819462391811340770616394703367589649) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((1002373936694506208664370568065938502863175395109522488906602763080089123023127964598738402187206304230661186233564811012244578374538403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (457985895712511518118562171593825728295488861944898389642328158049376941457555648915548701944155585747042940391540860919231554351600864452994231 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15753344528725315296508537719301843620002687107016698885756507682358857283509934410740626234454304529273888834848499404586548197628562086012427210385362617610479 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G026082P01AtanDown * q11EdgeS005G026082P01AtanH0) + ((q11EdgeS005G026082P01AtanDown * q11EdgeS005G026082P01AtanP6) / (13 : Rat))) = N3.frac (15753344528725315296508537719301843620002687107016698885756507682358857283509934410740626234454304529273888834848499404586548197628562086012427210385362617610479) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((14052215139 : Int) * 1099511627776 - (112417721111 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G026082P01AtanUp - q11EdgeS005G026082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((15753344528725315296508537719301843620002687107016698885756507682358857283509934410740626234454304529273888834848499404586548197628562086012427210385362617610479 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15753344528865934459957521589364427667218720283259144489092851307849308008756259280715762576812623717686383830689393808698911958956887540076900751196984458588399 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G026082P01AtanDown * q11EdgeS005G026082P01AtanH0) + ((q11EdgeS005G026082P01AtanDown * q11EdgeS005G026082P01AtanP6) / (13 : Rat))) + (q11EdgeS005G026082P01AtanUp - q11EdgeS005G026082P01AtanDown)) = N3.frac (15753344528865934459957521589364427667218720283259144489092851307849308008756259280715762576812623717686383830689393808698911958956887540076900751196984458588399) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G026082P01AtanSeries.lo = N3.frac (15753344528722141454251250014481281984153541894719611147943229536518635949374652228536325373807319776769415836639272397009634819462391811340770616394703367589649) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_02372d3b81780aff
  have hBridge52 : q11EdgeS005G026082P01AtanSeries.hi = N3.frac (15753344528865934459957521589364427667218720283259144489092851307849308008756259280715762576812623717686383830689393808698911958956887540076900751196984458588399) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7f399190000a39e9
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (15753344528722141454251250014481281984153541894719611147943229536518635949374652228536325373807319776769415836639272397009634819462391811340770616394703367589649 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (15753344528722141454251250014481281984153541894719611147943229536518635949374652228536325373807319776769415836639272397009634819462391811340770616394703367589649 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G026082P01AtanDown * q11EdgeS005G026082P01AtanH0) - ((q11EdgeS005G026082P01AtanDown * q11EdgeS005G026082P01AtanP6) / (13 : Rat))) = q11EdgeS005G026082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (15753344528865934459957521589364427667218720283259144489092851307849308008756259280715762576812623717686383830689393808698911958956887540076900751196984458588399 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (15753344528865934459957521589364427667218720283259144489092851307849308008756259280715762576812623717686383830689393808698911958956887540076900751196984458588399 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G026082P01AtanDown * q11EdgeS005G026082P01AtanH0) + ((q11EdgeS005G026082P01AtanDown * q11EdgeS005G026082P01AtanP6) / (13 : Rat))) + (q11EdgeS005G026082P01AtanUp - q11EdgeS005G026082P01AtanDown)) = q11EdgeS005G026082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_69b2ed1be6fcca0c : q11EdgeS005G026082P01AtanShifted.lo = N3.frac (5114563453866622657200892961061171807444727501579771061218883981626245736794136384683090873059008052296366119919543382067575287756435943954553786229152808670933603449262659649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G026082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ad44a99165d288b4 : q11EdgeS005G026082P01AtanShifted.hi = N3.frac (5114563453880335826872475792013218106203857799243855943823628271446499800548006457877446837309711039756009359233023438078606386297802996412974758552735298373090375786639566783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G026082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P01AtanShifted_exact : atanS q11EdgeS005G026082P01AtanReduced = q11EdgeS005G026082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G026082P01AtanReduced q11EdgeS005G026082P01AtanRatio q11EdgeS005G026082P01AtanIndex q11EdgeS005G026082P01AtanSeries q11EdgeS005G026082P01AtanShifted
    q11EdgeS005G026082P01AtanIndex_exact q11EdgeS005G026082P01AtanRatio_exact q11EdgeS005G026082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G026082P01AtanSeries.lo = N3.frac (15753344528722141454251250014481281984153541894719611147943229536518635949374652228536325373807319776769415836639272397009634819462391811340770616394703367589649) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_02372d3b81780aff
  have hBridge9 : q11EdgeS005G026082P01AtanSeries.hi = N3.frac (15753344528865934459957521589364427667218720283259144489092851307849308008756259280715762576812623717686383830689393808698911958956887540076900751196984458588399) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7f399190000a39e9
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (15753344528722141454251250014481281984153541894719611147943229536518635949374652228536325373807319776769415836639272397009634819462391811340770616394703367589649 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (5114563453866622657200892961061171807444727501579771061218883981626245736794136384683090873059008052296366119919543382067575287756435943954553786229152808670933603449262659649 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G026082P01AtanSeries.lo) = N3.frac (5114563453866622657200892961061171807444727501579771061218883981626245736794136384683090873059008052296366119919543382067575287756435943954553786229152808670933603449262659649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (15753344528865934459957521589364427667218720283259144489092851307849308008756259280715762576812623717686383830689393808698911958956887540076900751196984458588399 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (5114563453880335826872475792013218106203857799243855943823628271446499800548006457877446837309711039756009359233023438078606386297802996412974758552735298373090375786639566783 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G026082P01AtanSeries.hi) = N3.frac (5114563453880335826872475792013218106203857799243855943823628271446499800548006457877446837309711039756009359233023438078606386297802996412974758552735298373090375786639566783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G026082P01AtanShifted.lo = N3.frac (5114563453866622657200892961061171807444727501579771061218883981626245736794136384683090873059008052296366119919543382067575287756435943954553786229152808670933603449262659649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_69b2ed1be6fcca0c
  have hBridge21 : q11EdgeS005G026082P01AtanShifted.hi = N3.frac (5114563453880335826872475792013218106203857799243855943823628271446499800548006457877446837309711039756009359233023438078606386297802996412974758552735298373090375786639566783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ad44a99165d288b4
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (5114563453866622657200892961061171807444727501579771061218883981626245736794136384683090873059008052296366119919543382067575287756435943954553786229152808670933603449262659649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (5114563453866622657200892961061171807444727501579771061218883981626245736794136384683090873059008052296366119919543382067575287756435943954553786229152808670933603449262659649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G026082P01AtanSeries.lo) = q11EdgeS005G026082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (5114563453880335826872475792013218106203857799243855943823628271446499800548006457877446837309711039756009359233023438078606386297802996412974758552735298373090375786639566783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (5114563453880335826872475792013218106203857799243855943823628271446499800548006457877446837309711039756009359233023438078606386297802996412974758552735298373090375786639566783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G026082P01AtanSeries.hi) = q11EdgeS005G026082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G026082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_c4ef778a27f903be : q11EdgeS005G026082P01AtanPositive.lo = N3.frac (5114563453866622657200892961061171807444727501579771061218883981626245736794136384683090873059008052296366119919543382067575287756435943954553786229152808670933603449262659649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G026082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_553454a7aed93c4d : q11EdgeS005G026082P01AtanPositive.hi = N3.frac (5114563453880335826872475792013218106203857799243855943823628271446499800548006457877446837309711039756009359233023438078606386297802996412974758552735298373090375786639566783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G026082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P01AtanPositive_exact : atanP q11EdgeS005G026082P01AtanMagnitude = q11EdgeS005G026082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G026082P01AtanMagnitude q11EdgeS005G026082P01AtanReduced q11EdgeS005G026082P01AtanShifted q11EdgeS005G026082P01AtanPositive
    q11EdgeS005G026082P01AtanReduced_exact q11EdgeS005G026082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G026082P01AtanMagnitude = N3.frac (1503891687768963451393) (4160337121862500000000) := by simp only [q11EdgeS005G026082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (4160337121862500000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (1503891687768963451393 : Int) * 1 ≤ (1 : Int) * 4160337121862500000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G026082P01AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G026082P01AtanShifted.lo = N3.frac (5114563453866622657200892961061171807444727501579771061218883981626245736794136384683090873059008052296366119919543382067575287756435943954553786229152808670933603449262659649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_69b2ed1be6fcca0c
  have hBridge10 : q11EdgeS005G026082P01AtanShifted.hi = N3.frac (5114563453880335826872475792013218106203857799243855943823628271446499800548006457877446837309711039756009359233023438078606386297802996412974758552735298373090375786639566783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ad44a99165d288b4
  have hBridge11 : q11EdgeS005G026082P01AtanPositive.lo = N3.frac (5114563453866622657200892961061171807444727501579771061218883981626245736794136384683090873059008052296366119919543382067575287756435943954553786229152808670933603449262659649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c4ef778a27f903be
  have hBridge12 : q11EdgeS005G026082P01AtanPositive.hi = N3.frac (5114563453880335826872475792013218106203857799243855943823628271446499800548006457877446837309711039756009359233023438078606386297802996412974758552735298373090375786639566783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_553454a7aed93c4d
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (5114563453866622657200892961061171807444727501579771061218883981626245736794136384683090873059008052296366119919543382067575287756435943954553786229152808670933603449262659649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (5114563453866622657200892961061171807444727501579771061218883981626245736794136384683090873059008052296366119919543382067575287756435943954553786229152808670933603449262659649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G026082P01AtanShifted.lo = q11EdgeS005G026082P01AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (5114563453880335826872475792013218106203857799243855943823628271446499800548006457877446837309711039756009359233023438078606386297802996412974758552735298373090375786639566783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (5114563453880335826872475792013218106203857799243855943823628271446499800548006457877446837309711039756009359233023438078606386297802996412974758552735298373090375786639566783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G026082P01AtanShifted.hi = q11EdgeS005G026082P01AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G026082P01AtanValue_exact : atanI q11EdgeS005G026082P01AtanArgument = q11EdgeS005G026082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G026082P01AtanArgument q11EdgeS005G026082P01AtanMagnitude q11EdgeS005G026082P01AtanPositive q11EdgeS005G026082P01AtanValue
    q11EdgeS005G026082P01AtanMagnitude_exact q11EdgeS005G026082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G026082P01AtanArgument = N3.frac (-1503891687768963451393) (4160337121862500000000) := by simp only [q11EdgeS005G026082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (4160337121862500000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-1503891687768963451393 : Int) * 1 < (0 : Int) * 4160337121862500000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G026082P01AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G026082P01AtanPositive.lo = N3.frac (5114563453866622657200892961061171807444727501579771061218883981626245736794136384683090873059008052296366119919543382067575287756435943954553786229152808670933603449262659649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c4ef778a27f903be
  have hBridge10 : q11EdgeS005G026082P01AtanPositive.hi = N3.frac (5114563453880335826872475792013218106203857799243855943823628271446499800548006457877446837309711039756009359233023438078606386297802996412974758552735298373090375786639566783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_553454a7aed93c4d
  have hBridge11 : (-q11EdgeS005G026082P01AtanPositive.hi) = N3.frac (-5114563453880335826872475792013218106203857799243855943823628271446499800548006457877446837309711039756009359233023438078606386297802996412974758552735298373090375786639566783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (5114563453880335826872475792013218106203857799243855943823628271446499800548006457877446837309711039756009359233023438078606386297802996412974758552735298373090375786639566783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-381385321651 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (-5114563453880335826872475792013218106203857799243855943823628271446499800548006457877446837309711039756009359233023438078606386297802996412974758552735298373090375786639566783 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13105691407739737797837415116085555919891196221166357675558776866221547287132516608743878057047813862044458187748342696909566823834028982808022265606057355272393453416210235392 rfl
  have hInt14 : (-5114563453880335826872475792013218106203857799243855943823628271446499800548006457877446837309711039756009359233023438078606386297802996412974758552735298373090375786639566783 : Int) * 1099511627776 < ((-381385321651 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1639296585528433255636997873274364461268667875234627668668709101367487398772339923727812073834221413841710880904251642951452308276911770200696086920286836727606546583789764607 rfl
  have hBridge15 : (rdn (-q11EdgeS005G026082P01AtanPositive.hi)) = N3.frac (-381385321651) 1099511627776 := root129_rdn_cert (-381385321651 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G026082P01AtanPositive.lo) = N3.frac (-5114563453866622657200892961061171807444727501579771061218883981626245736794136384683090873059008052296366119919543382067575287756435943954553786229152808670933603449262659649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (5114563453866622657200892961061171807444727501579771061218883981626245736794136384683090873059008052296366119919543382067575287756435943954553786229152808670933603449262659649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-381385321649 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (-5114563453866622657200892961061171807444727501579771061218883981626245736794136384683090873059008052296366119919543382067575287756435943954553786229152808670933603449262659649 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13438492922042080534861663873492998065448711850941633251839942990529077798766250345536693820224231751956262243096204926424494812576714067958132157308863333883924862352937189375 rfl
  have hInt19 : (-5114563453866622657200892961061171807444727501579771061218883981626245736794136384683090873059008052296366119919543382067575287756435943954553786229152808670933603449262659649 : Int) * 1099511627776 ≤ (-381385321649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1306495071226090518612749115866922315711152245459352092387542977059956887138606186934996310657803523929906825556389413436524319534226685050586195217480858116075137647062810624 rfl
  have hBridge20 : (rup (-q11EdgeS005G026082P01AtanPositive.lo)) = N3.frac (-381385321649) 1099511627776 := root129_rup_cert (-381385321649 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G026082P01AtanValue.lo = N3.frac (-381385321651) (1099511627776) := by simp only [q11EdgeS005G026082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G026082P01AtanValue.hi = N3.frac (-381385321649) (1099511627776) := by simp only [q11EdgeS005G026082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-381385321651 : Int) * 1099511627776 = (-381385321651 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G026082P01AtanPositive.hi)) = q11EdgeS005G026082P01AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-381385321649 : Int) * 1099511627776 = (-381385321649 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G026082P01AtanPositive.lo)) = q11EdgeS005G026082P01AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G026082P01 : EV := ⟨⟨((46110136051 : Rat) / 549755813888), ((92220272105 : Rat) / 1099511627776)⟩, ⟨((-158850107675 : Rat) / 549755813888), ((-317700215349 : Rat) / 1099511627776)⟩, ⟨((-381385321651 : Rat) / 1099511627776), ((-381385321649 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G026082P01AtU_exact : edge q11EdgeS005G026082P01U q11EdgeS005G026082Y = q11EdgeS005G026082P01 := by
  refine q11Edge082_exact q11EdgeS005G026082P01U q11EdgeS005G026082Y q11EdgeS005G026082P01LogArgument q11EdgeS005G026082P01AtanArgument q11EdgeS005G026082P01LogValue q11EdgeS005G026082P01AtanValue q11EdgeS005G026082P01
    q11EdgeS005G026082P01LogArgument_exact q11EdgeS005G026082P01AtanArgument_exact q11EdgeS005G026082P01LogValue_exact q11EdgeS005G026082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G026082P01U = N3.frac (-1503891687768963451393) (5905877166353700402500) := by simp only [q11EdgeS005G026082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-1503891687768963451393 : Int) * 1 < (0 : Int) * 5905877166353700402500 := by decide +kernel
  have hBridge19 : q11EdgeS005G026082P01U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (2362350866541480161 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 2362350866541480161 ≤ (1664134848745000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G026082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G026082P01LogValue.lo = N3.frac (-158850107675) (274877906944) := by simp only [q11EdgeS005G026082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G026082P01LogValue.hi = N3.frac (-317700215349) (549755813888) := by simp only [q11EdgeS005G026082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-158850107675 : Int) * (549755813888 : Int) = (-158850107675 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P01LogValue.lo) = N3.frac (-158850107675) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-317700215349 : Int) * (1099511627776 : Int) = (-317700215349 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P01LogValue.hi) = N3.frac (-317700215349) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G026082P01AtanValue.lo = N3.frac (-381385321651) (1099511627776) := by simp only [q11EdgeS005G026082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G026082P01AtanValue.hi = N3.frac (-381385321649) (1099511627776) := by simp only [q11EdgeS005G026082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-317700215349 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1417211843125 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P01LogValue.hi) - (1 : Rat)) = N3.frac (-1417211843125) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5905877166353700402500 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (10389728986596267948982082207744 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-1503891687768963451393 : Int) * (-1417211843125 : Int) * (10389728986596267948982082207744 : Int) = (3410132977093471539391095805957 : Int) * 5905877166353700402500 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G026082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P01LogValue.hi) - (1 : Rat))) = N3.frac (3410132977093471539391095805957) (10389728986596267948982082207744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (40584878853891671675711258624 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (1664134848745000000 : Int) * (-381385321651 : Int) * (40584878853891671675711258624 : Int) = (-9916821946238282166843671875 : Int) * 2362350866541480161 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G026082Y * q11EdgeS005G026082P01AtanValue.lo) = N3.frac (-9916821946238282166843671875) (40584878853891671675711258624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (10389728986596267948982082207744 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (40584878853891671675711258624 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (10389728986596267948982082207744 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((3410132977093471539391095805957 : Int) * 40584878853891671675711258624 + (-9916821946238282166843671875 : Int) * 10389728986596267948982082207744) * (10389728986596267948982082207744 : Int) = (871426558856471304679115805957 : Int) * 10389728986596267948982082207744 * 40584878853891671675711258624 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G026082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G026082Y * q11EdgeS005G026082P01AtanValue.lo)) = N3.frac (871426558856471304679115805957) (10389728986596267948982082207744) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-158850107675 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-708605921563 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P01LogValue.lo) - (1 : Rat)) = N3.frac (-708605921563) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5905877166353700402500 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (3246790308311333734056900689920000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-1503891687768963451393 : Int) * (-708605921563 : Int) * (3246790308311333734056900689920000 : Int) = (1065666555342461801903601921087259 : Int) * 5905877166353700402500 * 549755813888 := by decide +kernel
  have hBridge67 : (q11EdgeS005G026082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P01LogValue.lo) - (1 : Rat))) = N3.frac (1065666555342461801903601921087259) (3246790308311333734056900689920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (40584878853891671675711258624 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (1664134848745000000 : Int) * (-381385321649 : Int) * (40584878853891671675711258624 : Int) = (-9916821946186277952820390625 : Int) * 2362350866541480161 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G026082Y * q11EdgeS005G026082P01AtanValue.hi) = N3.frac (-9916821946186277952820390625) (40584878853891671675711258624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (3246790308311333734056900689920000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (40584878853891671675711258624 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (3246790308311333734056900689920000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((1065666555342461801903601921087259 : Int) * 40584878853891671675711258624 + (-9916821946186277952820390625 : Int) * 3246790308311333734056900689920000) * (3246790308311333734056900689920000 : Int) = (272320799647559565677970671087259 : Int) * 3246790308311333734056900689920000 * 40584878853891671675711258624 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G026082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G026082Y * q11EdgeS005G026082P01AtanValue.hi)) = N3.frac (272320799647559565677970671087259) (3246790308311333734056900689920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (10389728986596267948982082207744 : Nat) := by decide +kernel
  have hInt79 : (92220272102 : Int) * 10389728986596267948982082207744 ≤ (871426558856471304679115805957 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (871426558856471304679115805957 : Int) * 1099511627776 < ((92220272102 : Int)+1) * 10389728986596267948982082207744 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G026082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G026082Y * q11EdgeS005G026082P01AtanValue.lo))) = N3.frac (92220272102) 1099511627776 := root129_rdn_cert (92220272102 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (3246790308311333734056900689920000 : Nat) := by decide +kernel
  have hInt83 : ((92220272105 : Int)-1) * 3246790308311333734056900689920000 < (272320799647559565677970671087259 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (272320799647559565677970671087259 : Int) * 1099511627776 ≤ (92220272105 : Int) * 3246790308311333734056900689920000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G026082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G026082Y * q11EdgeS005G026082P01AtanValue.hi))) = N3.frac (92220272105) 1099511627776 := root129_rup_cert (92220272105 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G026082P01.g.lo = N3.frac (46110136051) (549755813888) := by simp only [q11EdgeS005G026082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (92220272102 : Int) * 549755813888 = (46110136051 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G026082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G026082Y * q11EdgeS005G026082P01AtanValue.lo))) = q11EdgeS005G026082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G026082P01.g.hi = N3.frac (92220272105) (1099511627776) := by simp only [q11EdgeS005G026082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (92220272105 : Int) * 1099511627776 = (92220272105 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G026082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G026082Y * q11EdgeS005G026082P01AtanValue.hi))) = q11EdgeS005G026082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G026082P01.l.lo = N3.frac (-158850107675) (549755813888) := by simp only [q11EdgeS005G026082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-158850107675 : Int) * 549755813888 = (-158850107675 : Int) * 549755813888 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P01LogValue.lo) = q11EdgeS005G026082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G026082P01.l.hi = N3.frac (-317700215349) (1099511627776) := by simp only [q11EdgeS005G026082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-317700215349 : Int) * 1099511627776 = (-317700215349 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P01LogValue.hi) = q11EdgeS005G026082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G026082P01.a.lo = N3.frac (-381385321651) (1099511627776) := by simp only [q11EdgeS005G026082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-381385321651 : Int) * 1099511627776 = (-381385321651 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G026082P01AtanValue.lo = q11EdgeS005G026082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G026082P01.a.hi = N3.frac (-381385321649) (1099511627776) := by simp only [q11EdgeS005G026082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-381385321649 : Int) * 1099511627776 = (-381385321649 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G026082P01AtanValue.hi = q11EdgeS005G026082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G026082P01_exact : edge (q11EdgeS005G026082X - pinnedEdge 1) q11EdgeS005G026082Y = q11EdgeS005G026082P01 := by
  rw [q11EdgeS005G026082P01U_exact]
  exact q11EdgeS005G026082P01AtU_exact

end Li2Lean.P0.Q11Data
end
